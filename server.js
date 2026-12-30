// Головолом 3D — сервер. Без внешних зависимостей, нужен только Node.js 18+.
// Запуск: node server.js   (по умолчанию http://localhost:3000)
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const zlib = require('zlib');

const PORT = Number(process.env.PORT) || 3000;
const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data');
const DB_FILE = path.join(DATA_DIR, 'db.json');
const PUBLIC_DIR = path.join(__dirname, 'public');
const MAX_BODY = 256 * 1024;                    // максимум 256 КБ на запрос
const TOKEN_TTL = 1000 * 60 * 60 * 24 * 90;     // токен живёт 90 дней
const MAX_LEVEL = 1000;
const MAX_SCORE = 50_000_000;

// Админ: логин Lukmen. Пароль задаётся ТОЛЬКО в настройках хостинга (ADMIN_PASSWORD), в коде его нет.
// Пока ADMIN_PASSWORD не задан, админа на сервере нет ни у кого.
const ADMIN_LOGIN = String(process.env.ADMIN_LOGIN || 'Lukmen').trim().toLowerCase();
const ADMIN_PASSWORD = process.env.ADMIN_PASSWORD || '';
let control = {};
const modUid = new Map(), modGift = new Map(); // младшие админы: кто сейчас в игре и когда дарил
const PERMS = ['fly', 'news', 'luck', 'spy'], EVENTS = ['rain', 'sale', 'chest', 'dmg', 'moon', 'speed', 'heads', 'god', 'disco', 'gem5', 'jump', 'ice', 'tiny', 'freeze', 'fire', 'night', 'rainbow', 'cosmo'];
const goodMod = (m) => (!m ? null : m === true ? { p: ['fly', 'news'], t: 0 } : Array.isArray(m.p) && (!m.t || m.t > Date.now()) ? m : null);
const isMod = (key) => { const m = goodMod(db.users[key] && db.users[key].mod); return m ? modInfo(m) : false; };
const modInfo = (m) => ({ p: m.p.filter(p => PERMS.includes(p)), left: m.t ? Math.max(1, m.t - Date.now()) : 0 });
const guests = () => (db.gmods = db.gmods || {}); // права без аккаунта: ключ знает только браузер игрока
const guestMod = (gt) => (/^[a-f0-9]{48}$/.test(gt || '') ? goodMod(guests()[sha(gt)]) : null);
// Кто поддержал игру донатом. Деньги идут мимо игры, поэтому 💛 выдаёт только главный админ, вручную
const sups = () => (db.sup = db.sup || {}), supOk = (key) => !!(sups()[key] && sups()[key].ok), supUid = new Map(), supList = () => [...new Set(supUid.values())];
// Донат-магазин. Цены в гривнах (такие же в игре). Деньги идут в банку monobank мимо сервера, поэтому заказ подтверждает главный админ по коду
const PACKS = { g1: 29, g2: 59, g3: 129, g4: 269, g5: 499, s1: 49, s2: 149, s3: 599, p1: 45, p2: 55, p3: 129, p4: 249, p5: 349, k1: 99, k2: 79, k3: 89, w1: 39, w2: 69, h1: 25 };
const shopOpen = () => !!(db.cfg && db.cfg.shop); // магазин за гривны выключен, пока главный админ сам его не откроет
const ords = () => (db.orders = db.orders || {}); // код: { k: аккаунт, n: имя, id: товар, u: гривны, t: время, st: -1 отклонён, 0 ждёт оплаты, 1 «я оплатил», 2 выдан, 3 получен, 4 забран назад, 5 забрать без заказа }
const myOrds = (key) => Object.entries(ords()).filter(([, x]) => x.k === key).sort((a, b) => b[1].t - a[1].t).slice(0, 60).map(([o, x]) => ({ o, id: x.id, u: x.u, t: x.t, st: x.st, got: x.got }));
const ordCode = () => { let c; do c = String(crypto.randomInt(10000, 100000)); while (ords()[c]); return c; };
function ordClean() { const S = ords(), now = Date.now(); for (const o in S) if ((S[o].st === 0 && now - S[o].t > 2 * 86400000) || (S[o].st < 0 && now - S[o].t > 14 * 86400000)) delete S[o]; }
// ---------- Автовыдача: сервер сам находит оплату в банке monobank ----------
// Работает, если в настройках Render задан MONO_TOKEN (личный ключ с api.monobank.ua, только для чтения). Ключ видит только сервер.
const MONO_TOKEN = (process.env.MONO_TOKEN || '').trim().replace(/^["']|["']$/g, ''), MONO_JAR = (process.env.MONO_JAR || '9w5Y9k9pf3').trim(), MONO_URL = (process.env.MONO_URL || 'https://api.monobank.ua').replace(/\/+$/, ''), MONO_GAP = Number(process.env.MONO_GAP) || 62000;
const mono = { on: MONO_TOKEN.length > 20, jar: '', err: '', next: 0, busy: false, at: 0 }, pays = () => (db.pays = db.pays || {}); // какие платежи уже учтены
const heart = (k, u) => { sups()[k] = { n: db.users[k].name, a: ((sups()[k] || {}).a || 0) + u, t: Date.now(), ok: 1 }; };
function ordGive(o, auto) { const x = ords()[o]; x.st = 2; x.t = Date.now(); if (auto) x.a = 1; if (db.users[x.k]) heart(x.k, x.u); persist(); tellAll({ role: 1, supNew: x.n, ord: 1 }); }
async function monoGet(p) {
  const r = await fetch(MONO_URL + p, { headers: { 'X-Token': MONO_TOKEN }, signal: AbortSignal.timeout(15000) }); mono.next = Date.now() + MONO_GAP; // банк разрешает один запрос в минуту
  if (r.status === 429) throw new Error('wait'); if (r.status === 401 || r.status === 403) throw new Error('token'); if (!r.ok) throw new Error('bank'); return r.json();
}
function monoMatch(L) { // платёж → заказ: сначала по коду в комментарии, потом по сумме, если такой заказ один
  let n = 0; const S = pays(), O = ords(), open = () => Object.entries(O).filter(([, x]) => x.st === 0 || x.st === 1);
  for (const q of L.slice().sort((a, b) => a.time - b.time)) {
    const id = String(q.id || ''), sum = Number(q.amount) || 0, at = (Number(q.time) || 0) * 1000; if (!id || sum <= 0 || S[id]) continue; const text = `${q.comment || ''} ${q.description || ''}`, codes = text.match(/(?<!\d)\d{5}(?!\d)/g) || [];
    let o = codes.find(c => O[c] && (O[c].st === 0 || O[c].st === 1)); if (!o && codes.some(c => O[c])) { S[id] = Date.now(); continue; } // этот заказ уже закрыт
    if (!o) { const A = open().filter(([, x]) => x.u * 100 === sum && at >= (x.t0 || x.t) - 120000 && (x.st === 1 || at - x.t < 3 * 3600000)); if (A.length === 1 && A[0][1].st === 1) o = A[0][0]; } // без кода: только если такой заказ один и игрок нажал «Я оплатил»
    if (!o) continue; S[id] = Date.now(); O[o].got = Math.round((O[o].got || 0) * 100 + sum) / 100; if (O[o].got >= O[o].u) { ordGive(o, true); n++; } else { O[o].st = 1; O[o].t = Date.now(); persist(); tellAll({ ord: 1 }); } // доплату с тем же кодом складываем
  }
  const K = Object.keys(S); if (K.length > 3000) K.sort((a, b) => S[a] - S[b]).slice(0, K.length - 3000).forEach(k => delete S[k]); if (n) persist(); return n;
}
async function monoTick() {
  if (!mono.on || mono.busy || Date.now() < mono.next || !kvReady) return; const now = Date.now(), W = Object.values(ords()).filter(x => (x.st === 1 && now - x.t < 3 * 86400000) || (x.st === 0 && now - x.t < 3600000));
  if (mono.jar && !W.length) return; if (!mono.jar && mono.err === 'jar' && now - mono.at < 600000) return; mono.busy = true; mono.at = now;
  try {
    if (!mono.jar) { const c = await monoGet('/personal/client-info'), j = (c.jars || []).find(x => String(x.sendId || '').includes(MONO_JAR)); if (!j) throw new Error('jar'); mono.jar = j.id; mono.err = ''; }
    else { const from = Math.floor(Math.min(...W.map(x => x.t0 || x.t)) / 1000) - 600, L = await monoGet(`/personal/statement/${mono.jar}/${Math.max(from, Math.floor(now / 1000) - 2600000)}/${Math.floor(now / 1000)}`); mono.err = ''; if (Array.isArray(L)) monoMatch(L); }
  } catch (e) { const m = e.message; if (m !== 'wait') { mono.err = ['token', 'jar'].includes(m) ? m : 'bank'; console.error('monobank:', mono.err); if (m === 'token') mono.next = now + 600000; } } finally { mono.busy = false; }
}
setInterval(monoTick, Math.min(5000, MONO_GAP)).unref();
const cosNow = () => { const c = control.cos || {}; return { id: c.id || '', left: Math.max(0, (c.until || 0) - Date.now()) }; }; // «Космо», которое админ запустил сам
const abNow = () => (control.ab && control.ab.until > Date.now() ? { id: control.ab.id, left: control.ab.until - Date.now(), luck: control.ab.luck, ev: control.ab.ev } : { id: '', left: 0 });
function tellAll(data) { for (const room of rooms.values()) broadcast(room, null, 'admin', data); }
function dropStar(who) { const id = modUid.get(who); if (id) { modUid.delete(who); control.stars = [...new Set(modUid.values())]; } tellAll({ role: 1, stars: control.stars || [] }); }
const isAdmin = (key) => !!ADMIN_PASSWORD && key === ADMIN_LOGIN && !!db.users[key] && checkPassword(ADMIN_PASSWORD, db.users[key]);
const sameText = (a, b) => crypto.timingSafeEqual(crypto.createHash('sha256').update(a).digest(), crypto.createHash('sha256').update(b).digest());

fs.mkdirSync(DATA_DIR, { recursive: true });

// ---------- «База данных» в одном JSON-файле ----------
let db = { users: {}, sessions: {} };
try { db = Object.assign(db, JSON.parse(fs.readFileSync(DB_FILE, 'utf8'))); } catch {}
let saveTimer = null;
// ---------- Постоянное хранилище (Upstash Redis, бесплатно) ----------
// Бесплатный Render стирает файлы, когда сервис засыпает или обновляется. Если в настройках заданы
// UPSTASH_REDIS_REST_URL и UPSTASH_REDIS_REST_TOKEN, аккаунты и прогресс хранятся там и не пропадают.
const KV_URL = (process.env.UPSTASH_REDIS_REST_URL || '').trim().replace(/^["']|["']$/g, '').replace(/\/+$/, ''), KV_TOKEN = (process.env.UPSTASH_REDIS_REST_TOKEN || '').trim().replace(/^["']|["']$/g, '');
const KV_ON = /^https?:\/\//.test(KV_URL) && !!KV_TOKEN;
let kvReady = !KV_ON, kvTimer = null, kvBusy = null, kvErr = '';
const kvSent = { users: new Map(), sessions: new Map(), gmods: new Map(), sup: new Map(), orders: new Map(), pays: new Map(), cfg: new Map(), lvls: new Map() };
async function kv(...cmd) {
  const r = await fetch(KV_URL, { method: 'POST', headers: { Authorization: 'Bearer ' + KV_TOKEN, 'Content-Type': 'application/json' }, body: JSON.stringify(cmd), signal: AbortSignal.timeout(10000) });
  const j = await r.json().catch(() => ({})); if (!r.ok || j.error) throw new Error(j.error || 'HTTP ' + r.status); return j.result;
}
async function kvLoad() {
  try {
    for (const t of Object.keys(kvSent)) {
      const a = await kv('HGETALL', 'golovolom:' + t), L = Array.isArray(a) ? a.reduce((o, x, i) => (i % 2 ? o : { ...o, [x]: a[i + 1] }), {}) : a || {}; db[t] = db[t] || {};
      for (const k in L) { const str = typeof L[k] === 'string' ? L[k] : JSON.stringify(L[k]); try { db[t][k] = JSON.parse(str); kvSent[t].set(k, str); } catch {} }
    }
    kvReady = true; kvErr = ''; console.log(`Хранилище подключено, аккаунтов: ${Object.keys(db.users).length}`); kvSoon();
  } catch (e) { kvErr = e.message; console.error('Хранилище недоступно:', e.message); setTimeout(kvLoad, 4000); }
}
function kvSoon() { if (KV_ON && kvReady && !kvTimer) kvTimer = setTimeout(() => { kvTimer = null; kvFlush(); }, 5000); }
async function kvFlush() { // отправляем только то, что изменилось
  if (!KV_ON || !kvReady) return; if (kvBusy) await kvBusy; let ok; kvBusy = new Promise(r => { ok = r; });
  try {
    for (const t of Object.keys(kvSent)) {
      const sent = kvSent[t], cur = db[t] || {}, del = [...sent.keys()].filter(k => !(k in cur)); let set = [], size = 0;
      const push = async () => { if (!set.length) return; const part = set; set = []; size = 0; await kv('HSET', 'golovolom:' + t, ...part.flat()); part.forEach(([k, v]) => sent.set(k, v)); };
      for (const k in cur) { const v = JSON.stringify(cur[k]); if (sent.get(k) === v) continue; set.push([k, v]); size += v.length; if (size > 400000) await push(); }
      await push(); if (del.length) { await kv('HDEL', 'golovolom:' + t, ...del); del.forEach(k => sent.delete(k)); }
    }
    kvErr = '';
  } catch (e) { kvErr = e.message; console.error('Не сохранилось в хранилище, повторю:', e.message); setTimeout(kvSoon, 5000); } finally { kvBusy = null; ok(); }
}
function persist() {
  kvSoon();
  if (saveTimer) return;
  saveTimer = setTimeout(() => {
    saveTimer = null;
    const tmp = DB_FILE + '.tmp';
    try { fs.writeFileSync(tmp, JSON.stringify(db)); fs.renameSync(tmp, DB_FILE); }
    catch (e) { console.error('Ошибка записи БД:', e.message); }
  }, 300);
}
function flushSync() {
  try { fs.writeFileSync(DB_FILE + '.tmp', JSON.stringify(db)); fs.renameSync(DB_FILE + '.tmp', DB_FILE); } catch {}
}
let bye = false; // перед сном или обновлением Render даёт время: досохраняем всё
for (const sig of ['SIGINT', 'SIGTERM']) process.on(sig, async () => { if (bye) return; bye = true; flushSync(); try { await kvFlush(); } catch {} process.exit(0); });

// ---------- Утилиты ----------
const userKey = (login) => String(login).trim().toLowerCase();
function hashPassword(password, salt = crypto.randomBytes(16).toString('hex')) {
  const hash = crypto.scryptSync(password, salt, 64).toString('hex');
  return { salt, hash };
}
function checkPassword(password, rec) {
  const a = Buffer.from(hashPassword(password, rec.salt).hash, 'hex');
  const b = Buffer.from(rec.hash, 'hex');
  return a.length === b.length && crypto.timingSafeEqual(a, b);
}
const sha = (s) => crypto.createHash('sha256').update(s).digest('hex');
// Вход админа переживает обновление сайта: ключ подписан паролем из настроек сервера, а не лежит в базе
const adminSig = (ts) => crypto.createHmac('sha256', 'golovolom-admin:' + ADMIN_PASSWORD).update(ts).digest('hex').slice(0, 52);
function createSession(key) {
  if (ADMIN_PASSWORD && isAdmin(key)) { const ts = Math.floor(Date.now() / 1000).toString(16).padStart(12, '0'); return ts + adminSig(ts); }
  const token = crypto.randomBytes(32).toString('hex');
  db.sessions[sha(token)] = { user: key, exp: Date.now() + TOKEN_TTL };
  persist();
  return token;
}
function authUser(req) {
  const h = req.headers['authorization'] || '';
  const m = /^Bearer ([a-f0-9]{64})$/.exec(h);
  if (!m) return null;
  const id = sha(m[1]);
  const s = db.sessions[id];
  if (!s && ADMIN_PASSWORD) {
    const ts = m[1].slice(0, 12), age = Date.now() / 1000 - parseInt(ts, 16); if (!(age > -60 && age < 90 * 86400) || !sameText(m[1].slice(12), adminSig(ts))) return null;
    if (!db.users[ADMIN_LOGIN]) { db.users[ADMIN_LOGIN] = { name: process.env.ADMIN_LOGIN || 'Lukmen', ...hashPassword(ADMIN_PASSWORD), created: Date.now(), data: null, updatedAt: 0, best: null }; persist(); }
    return ADMIN_LOGIN;
  }
  if (!s) return null;
  if (s.exp < Date.now()) { delete db.sessions[id]; persist(); return null; }
  return db.users[s.user] ? s.user : null;
}

// Простой лимит попыток входа: 20 запросов в минуту с одного IP
const hits = new Map();
function rateLimited(ip) {
  const now = Date.now();
  const arr = (hits.get(ip) || []).filter(t => now - t < 60000);
  arr.push(now); hits.set(ip, arr);
  return arr.length > 20;
}
setInterval(() => { const now = Date.now(); for (const [k, v] of hits) if (!v.some(t => now - t < 60000)) hits.delete(k); }, 60000).unref();

function send(res, status, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(status, {
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': 'no-store',
    'Access-Control-Allow-Origin': '*',
    'Access-Control-Allow-Headers': 'Content-Type, Authorization',
    'Access-Control-Allow-Methods': 'GET, POST, PUT, OPTIONS'
  });
  res.end(body);
}
function readJson(req) {
  return new Promise((resolve, reject) => {
    let size = 0; const chunks = [];
    req.on('data', (c) => {
      size += c.length;
      if (size > MAX_BODY) { reject(Object.assign(new Error('too_large'), { status: 413 })); req.destroy(); return; }
      chunks.push(c);
    });
    req.on('end', () => {
      if (!chunks.length) return resolve({});
      try { resolve(JSON.parse(Buffer.concat(chunks).toString('utf8'))); }
      catch { reject(Object.assign(new Error('bad_json'), { status: 400 })); }
    });
    req.on('error', reject);
  });
}
const int = (v, min, max) => Math.max(min, Math.min(max, Math.floor(Number(v) || 0)));


// ---------- Комнаты для игры вдвоём (Server-Sent Events, без зависимостей) ----------
const rooms = new Map(); // code -> Map(peerId -> { res, state })
const ROOM_MAX = 8;
const roomMax = (code) => (/^world\d+$/.test(code) ? 26 : ROOM_MAX); // общий мир вместительнее личных комнат
function pickWorld() { // самый людный мир, где ещё есть место
  let best = '', n = 0; for (const [c, r] of rooms) if (/^world\d+$/.test(c) && r.size < 24 && r.size > n) { best = c; n = r.size; }
  for (let i = 1; !best && i < 999; i++) if (!rooms.has('world' + i)) best = 'world' + i;
  return best || 'world1';
}
const okCode = (c) => /^[a-z0-9]{3,8}$/.test(c);
const okPeer = (p) => /^[a-zA-Z0-9]{6,24}$/.test(p || '');
const fnum = (v, d = 0) => (typeof v === 'number' && isFinite(v) ? Math.max(-100000, Math.min(100000, v)) : d);
const fnum2 = (v) => (typeof v === 'number' && isFinite(v) ? Math.max(0, Math.min(1073741823, v)) : 0);
function cleanState(b) {
  b = b && typeof b === 'object' ? b : {};
  return {
    g: b.g === 1 ? 1 : 0,
    n: String(b.n == null ? '' : b.n).replace(/[\u0000-\u001f<>]/g, '').trim().slice(0, 16),
    l: Math.max(0, Math.min(MAX_LEVEL - 1, Math.floor(fnum(b.l)))),
    r: Math.max(0, Math.min(2, Math.floor(fnum(b.r)))),
    x: fnum(b.x), y: fnum(b.y, 1.8), z: fnum(b.z), w: fnum(b.w),
    d: String(b.d == null ? '' : b.d).replace(/[\u0000-\u001f]/g, '').slice(0, 1500),
    k: Math.floor(fnum2(b.k)), f: Math.floor(fnum2(b.f)), b: fnum(b.b), u: fnum(b.u),
    s: String(b.s == null ? '' : b.s).replace(/[^a-z0-9_-]/gi, '').slice(0, 12)
  };
}
function sse(res, event, data) { res.write('event: ' + event + '\ndata: ' + JSON.stringify(data) + '\n\n'); }
function broadcast(room, exceptPeer, event, data) {
  for (const [id, c] of room) if (id !== exceptPeer) sse(c.res, event, data);
}
function handleRoom(req, res, pathname) {
  const m = /^\/api\/room\/([a-z0-9]+)\/(stream|state)$/.exec(pathname);
  if (!m || !okCode(m[1])) return send(res, 404, { error: 'Не найдено.' });
  const code = m[1];
  const url = new URL(req.url, 'http://x');

  if (m[2] === 'stream' && req.method === 'GET') {
    const peer = url.searchParams.get('peer');
    if (!okPeer(peer)) return send(res, 400, { error: 'Некорректный peer.' });
    let room = rooms.get(code);
    if (!room) { room = new Map(); rooms.set(code, room); }
    if (!room.has(peer) && room.size >= roomMax(code)) return send(res, 429, { error: 'Комната заполнена.' });
    res.writeHead(200, {
      'Content-Type': 'text/event-stream; charset=utf-8', 'Cache-Control': 'no-store, no-transform',
      'Connection': 'keep-alive', 'X-Accel-Buffering': 'no', 'Access-Control-Allow-Origin': '*'
    });
    res.write('retry: 2000\n\n');
    const old = room.get(peer);
    if (old) { try { old.res.end(); } catch {} }
    const client = { res, state: null, at: Date.now() };
    room.set(peer, client);
    sse(res, 'admin', { ...control, ab: abNow(), cos: cosNow(), sup: supList() });
    sse(res, 'snapshot', [...room].filter(([id, c]) => id !== peer && c.state).map(([id, c]) => ({ peer: id, state: c.state })));
    const hb = setInterval(() => { try { if (Date.now() - client.at > 100000) res.end(); else sse(res, 'ping', 1); } catch {} }, 15000);
    req.on('close', () => {
      clearInterval(hb);
      const r = rooms.get(code);
      if (r && r.get(peer) === client) {
        r.delete(peer);
        broadcast(r, peer, 'leave', { peer });
        if (!r.size) rooms.delete(code);
      }
    });
    return;
  }

  if (m[2] === 'state' && req.method === 'POST') {
    return readJson(req).then((b) => {
      const room = rooms.get(code);
      const client = room && okPeer(b.peer) ? room.get(b.peer) : null;
      if (!client) return send(res, 404, { error: 'Нет подключения к комнате.' });
      client.state = cleanState(b.state); client.at = Date.now();
      broadcast(room, b.peer, 'state', { peer: b.peer, state: client.state });
      send(res, 200, { ok: true });
    });
  }
  return send(res, 405, { error: 'Метод не поддерживается.' });
}

// ---------- Уровни из редактора ----------
const LVL_ABC = '23456789ABCDEFGHJKLMNPQRSTUVWXYZ', LVL_CODE = /^[A-Z2-9]{8}$/, lvls = () => (db.lvls = db.lvls || {}), lvlHits = new Map(); // код без похожих знаков 0/O, 1/I
function lvlLimited(who, max) { const now = Date.now(), a = (lvlHits.get(who) || []).filter(t => now - t < 60000); a.push(now); lvlHits.set(who, a); if (lvlHits.size > 5000) lvlHits.clear(); return a.length > max; }
function cleanLvl(b) { // только числа в разумных пределах
  if (!Array.isArray(b.it) || b.it.length < 2 || b.it.length > 160) return null; const cnt = {}, it = [], half = (v, lo, hi) => Math.max(lo, Math.min(hi, Math.round(v * 2) / 2));
  for (const a of b.it) { if (!Array.isArray(a) || (a.length !== 9 && a.length !== 12) || !a.every(v => typeof v === 'number' && isFinite(v))) return null; const k = a[0]; if (!Number.isInteger(k) || k < 0 || k > 32) return null; cnt[k] = (cnt[k] || 0) + 1; it.push([k, half(a[1], -90, 90), half(a[2], -6, 40), half(a[3], -90, 90), int(a[4], 0, 3), half(a[5], 0, 24), half(a[6], 0, 34), half(a[7], 0, 24), int(a[8], 0, 5), ...(a.length === 12 ? [half(a[9], -90, 90), half(a[10], -6, 40), half(a[11], -90, 90)] : [])]); }
  if (cnt[0] !== 1 || cnt[1] !== 1 || (cnt[26] || 0) > 1) return null; return { n: String(b.n == null ? '' : b.n).replace(/[\u0000-\u001f<>]/g, '').trim().slice(0, 24) || 'Уровень', w: int(b.w, 0, 29), m: int(b.m, 0, 4), it };
}

const lvlInfo = (x, key) => ({ li: (x.l || []).length, me: key && (x.l || []).includes(key) ? 1 : 0, pl: x.p || 0, best: x.r && x.r[0] && db.users[x.r[0][0]] ? [db.users[x.r[0][0]].name, x.r[0][1]] : null }), lvlTop = (x) => (x.r || []).filter(q => db.users[q[0]]).slice(0, 5).map(q => [db.users[q[0]].name, q[1]]), seenPl = new Set();
function lvlPlay(c, x, ip) { const k = c + ip + Math.floor(Date.now() / 3600000); if (seenPl.size > 20000) seenPl.clear(); if (!seenPl.has(k)) { seenPl.add(k); x.p = (x.p || 0) + 1; persist(); } return x.p; }
const BAD_W = /(?<![а-яёa-z])(ху[йиеяё]|пизд|бля(?![а-яё])|бля[дт]|[её]б[аулн]|суч?к[аи](?![а-яё])|муда[кч]|гандон|пид[оа]р|шлюх|залуп|fuck|shit|bitch|porn|гитлер|hitler)/i, badName = (n) => { const s = String(n).toLowerCase(); return BAD_W.test(s) || BAD_W.test(s.replace(/[\s_.*-]+/g, '')) || /https?:|www\.|t\.me|@|\.(com|ru|ua|net|org)(?![a-z])/.test(s) || /\d{9,}/.test(s.replace(/[\s()+-]/g, '')); }; // мат, ссылки и телефоны

// ---------- Обмен питомцами ----------
const trades = new Map(), trHits = new Map(), trLimited = (k) => { const m = Math.floor(Date.now() / 60000), h = trHits.get(k); if (trHits.size > 3000) trHits.clear(); if (!h || h.m !== m) { trHits.set(k, { m, n: 1 }); return false; } return ++h.n > 220; };

// ---------- Мировой босс ----------
const WB_HP = Number(process.env.WB_HP) || 200000, WB_LEN = 600000, wbs = new Map(), wbHits = new Map();
const wbLimited = (ip) => { const m = Math.floor(Date.now() / 10000), h = wbHits.get(ip); if (wbHits.size > 5000) wbHits.clear(); if (!h || h.m !== m) { wbHits.set(ip, { m, n: 1 }); return false; } return ++h.n > 150; };
function wbNow() { // какой босс сейчас: часовой или тот, что пришёл с «Космо» от админа
  const now = Date.now(), h = Math.floor(now / 3600000), c = cosNow(), a = abNow(), L = []; if (now - h * 3600000 < WB_LEN) L.push(['h' + h, h * 3600000 + WB_LEN]); if (c.left > 0) L.push(['c' + c.id, now + c.left]); if (a.left > 0 && (a.ev || []).includes('cosmo')) L.push(['a' + a.id, now + a.left]);
  for (const [id, end] of L) { const e = wbs.get(id); if (!e) wbs.set(id, { id, end, hp: WB_HP, dead: false, p: new Map(), t: now }); else if (id[0] !== 'h') e.end = end; }
  while (wbs.size > 12) wbs.delete(wbs.keys().next().value); const E = L.map(x => wbs.get(x[0])).filter(Boolean); return E.filter(e => !e.dead && e.p.size).sort((x, y) => x.t - y.t)[0] || E.find(e => !e.dead) || E[E.length - 1] || null;
}

// ---------- API ----------
async function handleApi(req, res, pathname) {
  if (req.method === 'OPTIONS') return send(res, 204, {});
  const ip = req.socket.remoteAddress || '?';

  if (!kvReady && !/^\/api\/(room|world|health)/.test(pathname)) { for (let i = 0; i < 14 && !kvReady; i++) await new Promise(r => setTimeout(r, 500)); if (!kvReady) return send(res, 503, { error: 'Сервер загружает аккаунты. Попробуйте через минуту.' }); }
  if (pathname === '/api/world' && req.method === 'GET') return send(res, 200, { code: pickWorld() });
  if (pathname.startsWith('/api/room/')) return handleRoom(req, res, pathname);

  if (pathname === '/api/health') return send(res, 200, { ok: true, time: Date.now(), v: GAME.v, pwa: 1, store: !KV_ON ? 'none' : kvErr ? 'err' : kvReady ? 'ok' : 'wait' });

  if (pathname === '/api/register' && req.method === 'POST') {
    if (rateLimited(ip)) return send(res, 429, { error: 'Слишком много попыток. Подождите минуту.' });
    const b = await readJson(req);
    const login = String(b.login || '').trim();
    const password = String(b.password || '');
    if (login.length < 2 || login.length > 20) return send(res, 400, { error: 'Логин: от 2 до 20 символов.' });
    if (password.length < 4 || password.length > 64) return send(res, 400, { error: 'Пароль: от 4 до 64 символов.' });
    const key = userKey(login);
    if (key === ADMIN_LOGIN && ADMIN_PASSWORD && !sameText(password, ADMIN_PASSWORD)) return send(res, 403, { error: 'Этот логин занят администратором.' });
    if (db.users[key]) return send(res, 409, { error: 'Такой аккаунт уже существует. Нажмите «Войти».' });
    const { salt, hash } = hashPassword(password);
    db.users[key] = { name: login, salt, hash, created: Date.now(), data: null, updatedAt: 0, best: null };
    persist();
    return send(res, 200, { token: createSession(key), name: login, data: null, updatedAt: 0, admin: isAdmin(key), mod: isMod(key) });
  }

  if (pathname === '/api/login' && req.method === 'POST') {
    if (rateLimited(ip)) return send(res, 429, { error: 'Слишком много попыток. Подождите минуту.' });
    const b = await readJson(req);
    const key = userKey(b.login || '');
    // хостинг мог стереть базу: админ с верным паролем заводится сам
    if (!db.users[key] && key === ADMIN_LOGIN && ADMIN_PASSWORD && sameText(String(b.password || ''), ADMIN_PASSWORD)) db.users[key] = { name: String(b.login).trim(), ...hashPassword(ADMIN_PASSWORD), created: Date.now(), data: null, updatedAt: 0, best: null };
    const u = db.users[key];
    // пароль админа из настроек сервера всегда главный, даже если логин заняли раньше
    if (u && key === ADMIN_LOGIN && ADMIN_PASSWORD && !checkPassword(ADMIN_PASSWORD, u) && sameText(String(b.password || ''), ADMIN_PASSWORD)) {
      Object.assign(u, hashPassword(ADMIN_PASSWORD)); for (const t in db.sessions) if (db.sessions[t].user === key) delete db.sessions[t]; persist();
    }
    if (!u) return send(res, 404, { error: 'Аккаунт не найден. Нажмите «Создать аккаунт».' });
    if (!checkPassword(String(b.password || ''), u)) return send(res, 401, { error: 'Неверный пароль!' });
    return send(res, 200, { token: createSession(key), name: u.name, data: u.data, updatedAt: u.updatedAt, admin: isAdmin(key), mod: isMod(key) });
  }

  if (pathname === '/api/logout' && req.method === 'POST') {
    const m = /^Bearer ([a-f0-9]{64})$/.exec(req.headers['authorization'] || '');
    if (m) { delete db.sessions[sha(m[1])]; persist(); }
    return send(res, 200, { ok: true });
  }

  if (pathname === '/api/progress') {
    const key = authUser(req);
    if (!key) return send(res, 401, { error: 'Нужно войти в аккаунт.' });
    const u = db.users[key];
    if (req.method === 'GET') return send(res, 200, { data: u.data, updatedAt: u.updatedAt, name: u.name, admin: isAdmin(key), mod: isMod(key) });
    if (req.method === 'PUT') {
      const b = await readJson(req);
      if (!b.data || typeof b.data !== 'object' || Array.isArray(b.data)) return send(res, 400, { error: 'Нет данных.' });
      u.data = b.data;
      u.updatedAt = Date.now();
      persist();
      return send(res, 200, { ok: true, updatedAt: u.updatedAt });
    }
  }

  if (pathname === '/api/role' && req.method === 'POST') {
    const key = authUser(req), b = await readJson(req), g = guestMod(b.gt);
    const s = key && sups()[key], uid = String(b.uid || '');
    if (s && s.ok && /^[a-z0-9]{1,12}$/i.test(uid) && supUid.get(key) !== uid) { supUid.set(key, uid); tellAll({ sup: supList() }); }
    return send(res, 200, { admin: !!key && isAdmin(key), mod: (key && isMod(key)) || (g ? modInfo(g) : false), sup: s ? (s.ok ? 'ok' : 'wait') : '' });
  }
  if (pathname === '/api/support') { // список «Спасибо» и заявка игрока «донат отправлен»
    const key = authUser(req), S = sups(); let code = '';
    if (req.method === 'POST') {
      if (!key) return send(res, 401, { error: 'Нужно войти в аккаунт.' });
      const b = await readJson(req), O = ords(), own = (c) => (typeof c === 'string' && O[c] && O[c].k === key ? O[c] : null), open = Object.entries(O).filter(([, x]) => x.k === key && (x.st === 0 || x.st === 1)), name = db.users[key].name;
      const have = Object.prototype.hasOwnProperty, good = (id) => typeof id === 'string' && have.call(PACKS, id), full = () => open.length >= 6 || Object.values(O).filter(x => x.st === 0 || x.st === 1).length >= 1000; let x;
      if (b.buy !== undefined) { // новый заказ; такой же неоплаченный используем снова
        if (!shopOpen()) return send(res, 403, { error: 'Магазин за гривны сейчас закрыт.' }); if (!good(b.buy)) return send(res, 400, { error: 'Такого товара нет.' }); ordClean(); const same = open.find(([, q]) => q.id === b.buy && q.st === 0);
        if (same) { code = same[0]; O[code].t = Date.now(); O[code].u = PACKS[b.buy]; } else { if (full()) return send(res, 429, { error: 'Сначала оплатите или отмените прошлые заказы.' }); code = ordCode(); O[code] = { k: key, n: name, id: b.buy, u: PACKS[b.buy], t: Date.now(), t0: Date.now(), st: 0 }; } persist();
      } else if (b.paid !== undefined) { if ((x = own(b.paid)) && x.st === 0) { x.st = 1; x.t = Date.now(); persist(); tellAll({ ord: 1 }); setTimeout(monoTick, 300); } }
      else if (b.drop !== undefined) { if ((x = own(b.drop)) && x.st === 0) { delete O[b.drop]; persist(); } }
      else if (b.back && typeof b.back === 'object') { const c = String(b.back.o || ''); if (/^\d{5}$/.test(c) && !O[c] && good(b.back.id) && !full()) { O[c] = { k: key, n: name, id: b.back.id, u: PACKS[b.back.id], t: Date.now(), t0: Date.now() - 86400000, st: 1 }; persist(); tellAll({ ord: 1 }); } } // сервер перезапускался и забыл заказ
      else if (Array.isArray(b.got)) { for (const c of b.got.slice(0, 60)) if ((x = own(String(c))) && x.st === 2) x.st = 3; persist(); tellAll({ ord: 1 }); }
    } else if (req.method !== 'GET') return send(res, 405, { error: 'Метод не поддерживается.' });
    const list = Object.values(S).filter(x => x.ok).sort((x, y) => y.t - x.t).slice(0, 100).map(x => x.n);
    return send(res, 200, { list, shop: 1, open: shopOpen() ? 1 : 0, jar: MONO_JAR, auto: mono.on && !['token', 'jar'].includes(mono.err) ? 1 : 0, code, orders: key ? myOrds(key) : [], me: key && S[key] && S[key].ok ? 'ok' : '' });
  }
  if (pathname === '/api/claim' && req.method === 'POST') { // игрок с аккаунтом: права закрепляются за аккаунтом
    const key = authUser(req), b = await readJson(req), g = guestMod(b.gt); if (!key || !g) return send(res, 400, { error: 'Нет прав.' });
    if (!isAdmin(key)) { db.users[key].mod = { p: g.p, t: g.t }; const w = 'g:' + sha(b.gt), id = modUid.get(w); if (id) { modUid.delete(w); modUid.set(key, id); } } delete guests()[sha(b.gt)]; persist(); return send(res, 200, { ok: true });
  }

  if (pathname === '/api/admin' && req.method === 'POST') {
    const key = authUser(req);
    const b = await readJson(req), str = (v, n) => String(v == null ? '' : v).slice(0, n), boss = !!key && isAdmin(key);
    const acc = !boss && key ? isMod(key) : null, g = boss || acc ? null : guestMod(b.gt), mod = acc || g, who = acc || boss ? key : g ? 'g:' + sha(b.gt) : '';
    if (!boss && !mod) return send(res, 403, { error: 'Нет прав.' });
    const can = (p) => boss || mod.p.includes(p), CMD = {}; // к игрокам у младших админов доступа нет
    if (!boss) {
      if (b.sup !== undefined || b.supok !== undefined || b.supno !== undefined || b.ordok !== undefined || b.ordno !== undefined || b.ordbk !== undefined || b.shop !== undefined || b.give !== undefined || b.mod !== undefined || b.mods || b.grant || b.revoke || b.stats || b.delscore !== undefined || b.ev !== undefined || b.cos !== undefined || (b.cmd && !CMD[b.cmd.type])) return send(res, 403, { error: 'Это может только главный админ.' });
      if ((b.cmd && !can(CMD[b.cmd.type])) || (b.msg && !can('news')) || (Array.isArray(b.kick) && b.kick.length && !can('kick')) || (b.ab && !can('luck'))) return send(res, 403, { error: 'Этого права у вас нет.' });
    }
    if (boss && typeof b.delscore === 'string') { const u = db.users[userKey(b.delscore)]; if (u) { u.best = null; persist(); } return send(res, 200, { ok: true }); }
    if (b.stats) { let online = 0; for (const r of rooms.values()) online += r.size; return send(res, 200, { users: Object.keys(db.users).length, rooms: rooms.size, online, store: KV_ON ? (kvErr ? 'err' : 'ok') : 'none' }); }
    if (b.sup) { const L = Object.entries(sups()).map(([k, x]) => ({ k, n: x.n, a: x.a || 0, t: x.t, ok: x.ok ? 1 : 0 })).sort((x, y) => y.t - x.t), O = Object.entries(ords()).filter(([, x]) => x.st > 0).map(([o, x]) => ({ o, id: x.id, n: x.n, u: x.u, t: x.t, st: x.st, h: x.h, a: x.a, got: x.got })).sort((x, y) => y.t - x.t); return send(res, 200, { list: L.slice(0, 400), orders: O.slice(0, 400), open: shopOpen() ? 1 : 0, auto: mono.on ? mono.err || 'ok' : 'off', store: KV_ON ? (kvErr ? 'err' : 'ok') : 'none' }); }
    if (b.shop !== undefined) { db.cfg = { ...(db.cfg || {}), shop: b.shop ? 1 : 0 }; persist(); tellAll({ shop: b.shop ? 1 : 0 }); return send(res, 200, { ok: true }); }
    if (b.ordok !== undefined) { // админ нашёл платёж с этим кодом
      const x = typeof b.ordok === 'string' ? ords()[b.ordok] : null; if (!x || x.st < 0 || x.st > 1) return send(res, 404, { error: 'Этот заказ уже закрыт.' }); if (!db.users[x.k]) return send(res, 404, { error: 'Такого аккаунта нет. Проверьте логин.' });
      ordGive(b.ordok); return send(res, 200, { ok: true, name: x.n });
    }
    if (b.ordno !== undefined) { const x = typeof b.ordno === 'string' ? ords()[b.ordno] : null; if (x && x.st < 2) { x.st = -1; x.t = Date.now(); persist(); tellAll({ ord: 1 }); } return send(res, 200, { ok: true }); }
    if (b.ordbk !== undefined) { const x = typeof b.ordbk === 'string' ? ords()[b.ordbk] : null; if (!x || (x.st !== 2 && x.st !== 3)) return send(res, 404, { error: 'Этот заказ уже закрыт.' }); x.st = 4; x.t = Date.now(); persist(); tellAll({ ord: 1, ordWho: x.n }); return send(res, 200, { ok: true, name: x.n }); } // забрать выданное
    if (b.give !== undefined) { // выдать вручную, без заказа
      const k = userKey((b.give || {}).k || ''), id = (b.give || {}).id; if (!db.users[k]) return send(res, 404, { error: 'Такого аккаунта нет. Проверьте логин.' }); if (typeof id !== 'string' || !Object.prototype.hasOwnProperty.call(PACKS, id)) return send(res, 400, { error: 'Такого товара нет.' });
      ords()[ordCode()] = { k, n: db.users[k].name, id, u: PACKS[id], t: Date.now(), t0: Date.now(), st: b.give.take ? 5 : 2, h: 1 }; if (!b.give.take) heart(k, 0); persist(); tellAll(b.give.take ? { ord: 1, ordWho: db.users[k].name } : { role: 1, supNew: db.users[k].name, ord: 1 }); return send(res, 200, { ok: true, name: db.users[k].name });
    }
    if (typeof b.supok === 'string') { // проверил в банке, что деньги пришли, и выдал 💛
      const k = userKey(b.supok), u = db.users[k]; if (!u) return send(res, 404, { error: 'Такого аккаунта нет. Проверьте логин.' });
      sups()[k] = { n: u.name, a: (sups()[k] || {}).a || 0, t: Date.now(), ok: 1 }; persist(); tellAll({ role: 1, supNew: u.name }); return send(res, 200, { ok: true, name: u.name });
    }
    if (typeof b.supno === 'string') { const k = userKey(b.supno); delete sups()[k]; supUid.delete(k); persist(); tellAll({ role: 1, sup: supList() }); return send(res, 200, { ok: true }); }
    const left = (m) => (m.t ? Math.max(1, m.t - Date.now()) : 0), perm = () => ({ p: PERMS.filter(p => Array.isArray(b.p) && b.p.includes(p)), t: Number(b.t) > 0 ? Date.now() + Math.min(43200, Number(b.t)) * 60000 : 0 });
    if (boss && b.mods) {
      const L = []; for (const k in db.users) { const m = goodMod(db.users[k].mod); if (m) L.push({ n: db.users[k].name, acc: 1, k: 'a:' + k, p: m.p, left: left(m) }); }
      for (const h in guests()) { const m = goodMod(guests()[h]); if (m) L.push({ n: m.n, k: 'g:' + h, p: m.p, left: left(m) }); else delete guests()[h]; } return send(res, 200, { mods: L });
    }
    if (boss && typeof b.revoke === 'string') { const k = b.revoke.slice(2); if (b.revoke[0] === 'a' && db.users[k]) { delete db.users[k].mod; dropStar(k); } else { delete guests()[k]; dropStar('g:' + k); } persist(); return send(res, 200, { ok: true }); }
    if (boss && typeof b.mod === 'string') { // права по логину
      const k = userKey(b.mod), u = db.users[k], m = perm(); if (!u) return send(res, 404, { error: 'Такого аккаунта нет. Выдайте права кнопкой, когда игрок в сети.' });
      if (k === key) return send(res, 400, { error: 'Вы и так главный админ.' }); if (!m.p.length) return send(res, 400, { error: 'Не выбраны права.' });
      u.mod = m; persist(); tellAll({ role: 1 }); return send(res, 200, { ok: true, name: u.name });
    }
    if (boss && typeof b.grant === 'string') { // права игроку в сети: ключ уходит только в его соединение
      const m = perm(); let c = null; for (const r of rooms.values()) if (r.has(b.grant)) c = r.get(b.grant); if (!c) return send(res, 404, { error: 'Игрок уже вышел.' }); if (!m.p.length) return send(res, 400, { error: 'Не выбраны права.' });
      const id = str(b.uid, 12); for (const [w, u] of modUid) if (u === id && w.startsWith('g:')) delete guests()[w.slice(2)];
      const gt = crypto.randomBytes(24).toString('hex'); guests()[sha(gt)] = { ...m, n: str(b.name, 16).replace(/[<>]/g, '') || 'Игрок' }; persist(); sse(c.res, 'mod', { gt }); return send(res, 200, { ok: true });
    }
    const setAb = (id, ms, luck, ev) => { const l = Math.max(0, Math.min(90000000, ms || 0)); control.ab = { id: str(id, 12), until: Date.now() + l, luck: Math.max(1, Math.min(1000, Number(luck) || 1)), ev: EVENTS.filter(e => Array.isArray(ev) && ev.includes(e)) }; out.ab = abNow(); };
    const out = {}, uid = str(b.adm, 12), TYPES = boss ? ['gift', 'heal', 'jump', 'party', 'case', 'pet', 'unpet', 'hunt', 'luck', 'tp'] : ['gift', 'heal', 'jump', 'party'];
    if (b.cmd && typeof b.cmd === 'object' && TYPES.includes(b.cmd.type) && !(b.cmd.type === 'tp' && b.cmd.to === 'all')) {
      const c = out.cmd = { type: b.cmd.type, to: str(b.cmd.to, 12), n: Math.max(0, Math.min(boss ? 5000 : 50, Number(b.cmd.n) || 0)), id: str(b.cmd.id, 12), t: Date.now() };
      if (boss) { if (b.cmd.r) c.r = str(b.cmd.r, 8); if (c.type === 'tp' && Array.isArray(b.cmd.pos)) c.pos = b.cmd.pos.slice(0, 3).map(v => fnum(v)); if (b.cmd.no) c.no = int(b.cmd.no, 1, 999); if (b.cmd.nm) c.nm = str(b.cmd.nm, 16); } else c.m = 1;
      if (mod && c.type === 'gift') { const last = modGift.get(who) || 0; if (Date.now() - last < 30000) return send(res, 429, { error: 'Дарить можно раз в 30 секунд.' }); modGift.set(who, Date.now()); }
    }
    if (typeof b.msg === 'string' && b.nid) Object.assign(out, { msg: (mod ? '⭐ ' : '') + b.msg.slice(0, 140), nid: str(b.nid, 12), nt: Date.now() });
    if (Array.isArray(b.kick)) out.kick = b.kick.slice(0, 8).map(x => str(x, 12)).filter(x => boss || (x !== control.adm && !(control.stars || []).includes(x)));
    if (boss) {
      if (typeof b.ev === 'number') control.ev = out.ev = b.ev;
      if (b.ab && typeof b.ab === 'object') setAb(b.ab.id, Number(b.ab.until) - Date.now(), b.ab.luck, b.ab.ev);
      if (b.cos && typeof b.cos === 'object') { control.cos = { id: str(b.cos.id, 12), until: Date.now() + Math.max(0, Math.min(3600000, Number(b.cos.left) || 0)) }; out.cos = cosNow(); }
      if (uid) control.adm = out.adm = uid;
    } else if (uid) {
      if (b.ab) { if (control.ab && control.ab.until > Date.now()) return send(res, 429, { error: 'Абьюз уже идёт.' }); const last = modGift.get('l' + who) || 0; if (Date.now() - last < 600000) return send(res, 429, { error: 'Удачу можно включать раз в 10 минут.' }); modGift.set('l' + who, Date.now()); setAb('m' + Date.now().toString(36).slice(-8), 180000, 2, []); }
      modUid.set(who, uid); control.stars = [...new Set(modUid.values())]; out.stars = control.stars; }
    for (const room of rooms.values()) broadcast(room, null, 'admin', out);
    return send(res, 200, { ok: true, ab: out.ab, cos: out.cos });
  }

  if (pathname === '/api/wb') { // Мировой босс: здоровье одно на всех, живёт в памяти, пока идёт «Космо»
    if (req.method !== 'POST') return send(res, 405, { error: 'Метод не поддерживается.' }); if (wbLimited(ip)) return send(res, 429, { error: 'Слишком часто.' });
    const b = await readJson(req), uid = String(b.uid || '').replace(/[^a-z0-9]/gi, '').slice(0, 12), id = String(b.id || ''), now = Date.now(), cur = wbNow(), e = (id && wbs.get(id)) || cur; if (!e) return send(res, 200, { ev: null });
    const d = Math.max(0, Math.min(1e6, Math.floor(Number(b.d) || 0))); if (uid && d && !e.dead && now < e.end + 2500) {
      let p = e.p.get(uid); if (!p && e.p.size < 400) { p = { n: '', d: 0, t: now - 2500 }; e.p.set(uid, p); }
      if (p) { const x = Math.min(d, e.hp, Math.ceil(Math.min(15000, now - p.t + 300) * 15)); p.t = now; p.n = String(b.n || 'Игрок').replace(/[\u0000-\u001f<>]/g, '').trim().slice(0, 16) || 'Игрок'; p.d += x; e.hp -= x; if (e.hp <= 0) { e.hp = 0; e.dead = true; } }
    }
    const L = [...e.p.entries()].sort((x, y) => y[1].d - x[1].d), k = uid ? L.findIndex(x => x[0] === uid) : -1;
    return send(res, 200, { ev: { id: e.id, left: Math.max(0, e.end - now), hp: e.hp, max: WB_HP, n: L.length, dead: e.dead, over: e.dead || now > e.end, me: k < 0 ? [0, 0] : [L[k][1].d, k + 1], top: L.slice(0, 5).map(x => [x[1].n, x[1].d]) } });
  }

  if (pathname === '/api/trade') { // обмен питомцами: оба согласны с одной и той же версией сделки, итог записан в аккаунты обоих
    if (req.method !== 'POST') return send(res, 405, { error: 'Метод не поддерживается.' }); const key = authUser(req); if (!key) return send(res, 401, { error: 'Чтобы меняться, войди в аккаунт.' }); if (trLimited(key)) return send(res, 429, { error: 'Слишком часто. Подождите минуту.' });
    const b = await readJson(req), u = db.users[key], now = Date.now(), pets = (v, n) => [...new Set((Array.isArray(v) ? v : []).filter(x => typeof x === 'string' && /^[a-z]{2,8}$/.test(x)))].slice(0, n), saved = () => (u.data && Array.isArray(u.data.pets) ? u.data.pets : null);
    for (const [id, t] of trades) if (now - t.t > 600000 || (t.st === 'wait' && now - t.t > 45000)) trades.delete(id);
    const view = (t) => { const me = t.a.k === key ? t.a : t.b, he = t.a.k === key ? t.b : t.a, s = (q) => (q ? { n: q.n, of: q.of, ok: q.ok } : { n: '', of: [], ok: false }); return { id: t.id, st: t.st, ver: t.ver, lock: Math.max(0, t.lock - now), me: s(me), he: { ...s(he), have: he ? he.have : [] }, tr: t.st === 'done' ? u.tr || [] : undefined }; };
    const leave = () => { for (const t of trades.values()) if ((t.st === 'wait' || t.st === 'open') && (t.a.k === key || (t.b && t.b.k === key))) { t.st = 'end'; t.t = now; } };
    if (b.a === 'late') return send(res, 200, { tr: u.tr || [] });
    if (b.a === 'ack') { const ids = Array.isArray(b.ids) ? b.ids : []; if (u.tr) { u.tr = u.tr.filter(x => !ids.includes(x.id)); if (!u.tr.length) delete u.tr; persist(); } return send(res, 200, { ok: true }); }
    if (b.a === 'new' || b.a === 'join') {
      if (u.tr && u.tr.length) return send(res, 409, { error: 'Прошлый обмен ещё сохраняется. Попробуй через минуту.', tr: u.tr }); const have = pets(b.have, 80).filter(x => !saved() || saved().includes(x)); if (!have.length) return send(res, 400, { error: 'У тебя пока нет питомцев для обмена.' }); const side = { k: key, n: u.name, have, of: [], ok: false };
      if (b.a === 'new') { leave(); if (trades.size > 500) return send(res, 429, { error: 'Сейчас слишком много обменов. Попробуй позже.' }); const id = crypto.randomBytes(6).toString('hex'), t = { id, a: side, b: null, st: 'wait', ver: 0, lock: 0, t: now }; trades.set(id, t); return send(res, 200, view(t)); }
      const t = trades.get(String(b.id || '')); if (!t || t.st !== 'wait') return send(res, 404, { error: 'Предложение уже не действует.' }); if (t.a.k === key) return send(res, 400, { error: 'Нельзя меняться с самим собой.' }); leave(); t.b = side; t.st = 'open'; t.t = now; return send(res, 200, view(t));
    }
    const t = trades.get(String(b.id || '')); if (b.a === 'no') { if (t && t.st === 'wait') { t.st = 'end'; t.t = now; } else if (t && t.st === 'open' && (t.a.k === key || t.b.k === key)) { t.st = 'end'; t.t = now; } return send(res, 200, { ok: true }); }
    if (!t || (t.a.k !== key && !(t.b && t.b.k === key))) return send(res, 404, { error: 'Обмен уже закончился.' }); if (b.a === 'get') { if (t.st === 'wait' || t.st === 'open') { const me = t.a.k === key ? t.a : t.b, he = t.a.k === key ? t.b : t.a; me.s = now; if (t.st === 'open' && he && now - (he.s || t.t) > 25000) { t.st = 'end'; t.t = now; } } return send(res, 200, view(t)); }
    if (t.st !== 'open') return send(res, 200, view(t)); const me = t.a.k === key ? t.a : t.b, he = t.a.k === key ? t.b : t.a; me.s = now;
    if (b.a === 'set') { const of = pets(b.of, 4); if (of.some(x => !me.have.includes(x))) return send(res, 400, { error: 'Питомец ещё сохраняется. Попробуй через минуту.' }); if (of.some(x => he.have.includes(x))) return send(res, 400, { error: 'У другого игрока уже есть такой питомец.' }); me.of = of; me.ok = he.ok = false; t.ver++; t.lock = now + 3000; t.t = now; return send(res, 200, view(t)); }
    if (b.a === 'ok') {
      if (b.ver !== t.ver) return send(res, 409, { error: 'Обмен изменился. Проверь ещё раз.' }); if (!me.of.length || !he.of.length) return send(res, 400, { error: 'Каждый должен положить питомца.' }); if (now < t.lock) return send(res, 400, { error: 'Подожди пару секунд и проверь обмен.' }); me.ok = true; t.t = now;
      if (he.ok) { const put = (s, o) => { const x = db.users[s.k]; if (x) x.tr = (x.tr || []).concat({ id: t.id, out: s.of, in: o.of }).slice(-20); }; put(t.a, t.b); put(t.b, t.a); t.st = 'done'; persist(); } return send(res, 200, view(t));
    }
    return send(res, 400, { error: 'Непонятный запрос.' });
  }

  if (pathname === '/api/lvl') { // уровни игроков: хранятся по коду, открыть может любой, менять — только автор, удалять — автор и главный админ
    const S = lvls(), key = authUser(req);
    if (req.method === 'GET') {
      const url = new URL(req.url, 'http://x'); if (url.searchParams.get('mine')) { if (!key) return send(res, 401, { error: 'Нужно войти в аккаунт.' }); return send(res, 200, { list: Object.entries(S).filter(([, x]) => x.k === key).map(([c, x]) => ({ c, n: x.n, w: x.w, m: x.m, it: x.it, t: x.t, o: x.o ? 1 : 0, li: (x.l || []).length, pl: x.p || 0 })) }); }
      if (url.searchParams.get('top')) { // общий список
        if (lvlLimited('t' + ip, 60)) return send(res, 429, { error: 'Слишком часто. Подождите минуту.' }); const by = url.searchParams.get('top'), adm = key && isAdmin(key), now = Date.now(), q = String(url.searchParams.get('q') || '').trim().toLowerCase().slice(0, 24), age = (x) => (now - x.t) / 86400000, sc = by === 'new' ? (x) => x.t : by === 'like' ? (x) => (x.l || []).length * 1e6 + (x.p || 0) : (x) => ((x.l || []).length * 5 + Math.sqrt(x.p || 0) + 2) / Math.pow(age(x) + 2, 0.7);
        const all = Object.entries(S).filter(([, x]) => x.o && (!x.h || adm) && db.users[x.k] && (!q || x.n.toLowerCase().includes(q) || db.users[x.k].name.toLowerCase().includes(q))); return send(res, 200, { n: all.length, list: all.sort((a, b) => sc(b[1]) - sc(a[1])).slice(0, 60).map(([c, x]) => ({ c, by: db.users[x.k].name, n: x.n, w: x.w, k: x.it.length, b: x.it.some(i => i[0] === 26) ? 1 : 0, ...lvlInfo(x, key), h: x.h ? 1 : undefined })) });
      }
      if (lvlLimited(ip, 40)) return send(res, 429, { error: 'Слишком много попыток. Подождите минуту.' }); const c = String(url.searchParams.get('c') || ''), x = LVL_CODE.test(c) && Object.prototype.hasOwnProperty.call(S, c) ? S[c] : null; if (!x) return send(res, 404, { error: 'Уровня с таким кодом нет. Проверь буквы и цифры.' });
      return send(res, 200, { c, n: x.n, by: db.users[x.k] ? db.users[x.k].name : '', w: x.w, m: x.m, it: x.it, mine: key === x.k, ...lvlInfo(x, key), top: lvlTop(x), pc: url.searchParams.get('play') ? lvlPlay(c, x, ip) : undefined });
    }
    if (req.method !== 'POST') return send(res, 405, { error: 'Метод не поддерживается.' }); if (!key) return send(res, 401, { error: 'Нужно войти в аккаунт.' }); const b = await readJson(req);
    if (b.del !== undefined) { const c = String(b.del), x = LVL_CODE.test(c) && Object.prototype.hasOwnProperty.call(S, c) ? S[c] : null; if (!x) return send(res, 404, { error: 'Такого уровня уже нет.' }); if (x.k !== key && !isAdmin(key)) return send(res, 403, { error: 'Это не твой уровень.' }); delete S[c]; persist(); return send(res, 200, { ok: true }); }
    const at = (v) => { const c = String(v || ''); return LVL_CODE.test(c) && Object.prototype.hasOwnProperty.call(S, c) ? S[c] : null; }, gone = () => send(res, 404, { error: 'Такого уровня уже нет.' });
    if (b.like !== undefined || b.win !== undefined || b.rep !== undefined || b.vis !== undefined || b.show !== undefined) {
      if (lvlLimited('a' + key, 40)) return send(res, 429, { error: 'Слишком часто. Подождите минуту.' });
      if (b.like !== undefined) { const x = at(b.like); if (!x) return gone(); if (x.k === key) return send(res, 400, { error: 'Свой уровень лайкать нельзя.' }); x.l = x.l || []; const i = x.l.indexOf(key); if (i >= 0) x.l.splice(i, 1); else if (x.l.length < 5000) x.l.push(key); persist(); return send(res, 200, lvlInfo(x, key)); }
      if (b.win !== undefined) { // рекорд: только лучшее время каждого игрока, хранятся 10 лучших
        const x = at(b.win), t = Math.round(Number(b.t)); if (!x) return gone(); if (!(t >= 1000 && t <= 3600000)) return send(res, 400, { error: 'Странное время.' }); x.r = x.r || []; const old = x.r.find(q => q[0] === key); if (!old || t < old[1]) { x.r = x.r.filter(q => q[0] !== key).concat([[key, t]]).sort((a, c) => a[1] - c[1]).slice(0, 10); persist(); } const i = x.r.findIndex(q => q[0] === key); return send(res, 200, { place: i + 1, best: i >= 0 ? x.r[i][1] : 0, now: !old || t < old[1], top: lvlTop(x), ...lvlInfo(x, key) }); }
      if (b.rep !== undefined) { const x = at(b.rep); if (!x) return gone(); if (x.k !== key) { x.rp = x.rp || []; if (!x.rp.includes(key)) x.rp.push(key); if (x.rp.length >= 3 && x.h !== 0) x.h = 1; persist(); } return send(res, 200, { ok: true }); }
      if (b.show !== undefined) { const x = at(b.show); if (!x) return gone(); if (!isAdmin(key)) return send(res, 403, { error: 'Только для главного админа.' }); x.h = 0; x.rp = []; persist(); return send(res, 200, { ok: true }); }
      const x = at(b.vis); if (!x) return gone(); if (x.k !== key) return send(res, 403, { error: 'Это не твой уровень.' }); if (b.on && badName(x.n)) return send(res, 400, { error: 'Поменяй название уровня: такое в общий список нельзя.' }); x.o = b.on ? 1 : 0; persist(); return send(res, 200, { o: x.o });
    }
    if (lvlLimited('u' + key, 12)) return send(res, 429, { error: 'Слишком часто. Подождите минуту.' }); const L = cleanLvl(b); if (!L) return send(res, 400, { error: 'В уровне ошибка. Нужны старт и финиш.' });
    let c = String(b.c || ''); if (!LVL_CODE.test(c) || !Object.prototype.hasOwnProperty.call(S, c) || S[c].k !== key) { if (Object.values(S).filter(x => x.k === key).length >= 20) return send(res, 429, { error: 'Можно выложить 20 уровней. Удали старый.' }); if (Object.keys(S).length >= 1500) return send(res, 429, { error: 'На сайте уже очень много уровней.' }); do c = Array.from({ length: 8 }, () => LVL_ABC[crypto.randomInt(LVL_ABC.length)]).join(''); while (S[c]); }
    if (b.o && badName(L.n)) return send(res, 400, { error: 'Поменяй название уровня: такое в общий список нельзя.' }); const z = S[c], same = z && JSON.stringify([z.w, z.m, z.it]) === JSON.stringify([L.w, L.m, L.it]); // лайки остаются, а рекорды сбрасываются, если уровень изменился
    S[c] = { ...L, k: key, t: z ? z.t : Date.now(), o: b.o === undefined ? (z && z.o) || 0 : b.o ? 1 : 0, l: (z && z.l) || [], p: (z && z.p) || 0, r: same ? z.r || [] : [], rp: (z && z.rp) || [], h: z ? z.h : undefined }; persist(); return send(res, 200, { c, o: S[c].o });
  }

  if (pathname === '/api/score' && req.method === 'POST') {
    const key = authUser(req);
    if (!key) return send(res, 401, { error: 'Нужно войти в аккаунт.' });
    const b = await readJson(req);
    const rec = {
      level: int(b.level, 1, MAX_LEVEL),
      fragments: int(b.fragments, 0, 100000),
      score: int(b.score, 0, MAX_SCORE)
    };
    const u = db.users[key];
    if (!u.best || rec.score > u.best.score || rec.level > u.best.level) {
      u.best = {
        level: Math.max(rec.level, u.best ? u.best.level : 0),
        fragments: Math.max(rec.fragments, u.best ? u.best.fragments : 0),
        score: Math.max(rec.score, u.best ? u.best.score : 0),
        at: Date.now()
      };
      persist();
    }
    return send(res, 200, { ok: true, best: u.best });
  }

  if (pathname === '/api/leaderboard' && req.method === 'GET') {
    const list = Object.entries(db.users)
      .filter(([, u]) => u.best)
      .map(([k, u]) => ({ name: u.name, level: u.best.level, fragments: u.best.fragments, score: u.best.score, sup: supOk(k) ? 1 : 0 }))
      .sort((a, b) => b.score - a.score || b.level - a.level)
      .slice(0, 20);
    return send(res, 200, { list });
  }

  return send(res, 404, { error: 'Не найдено.' });
}

// ---------- Раздача самой игры ----------
// Иконка игры (картинка записана прямо в файл, чтобы не загружать лишние файлы)
const ICON192 = Buffer.from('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', 'base64');
const ICON512 = Buffer.from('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', 'base64');
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8',
  '.json': 'application/json', '.png': 'image/png', '.jpg': 'image/jpeg', '.svg': 'image/svg+xml', '.ico': 'image/x-icon',
  '.mp3': 'audio/mpeg', '.ogg': 'audio/ogg', '.wav': 'audio/wav', '.woff2': 'font/woff2' };
// Игра — один файл index.html: лежит либо в папке public/, либо рядом с server.js
// Подходит и index.html, и index_2.html, и «index (3).html»: берём файл с самым большим номером
function findIndex() {
  for (const dir of [PUBLIC_DIR, __dirname]) {
    let names = []; try { names = fs.readdirSync(dir); } catch {}
    const found = names.map((n) => ({ n, m: /^index(?:[ _-]*\(?(\d+)\)?)?\.html$/i.exec(n) })).filter((x) => x.m).sort((a, b) => Number(b.m[1] || 0) - Number(a.m[1] || 0));
    if (found.length) return path.join(dir, found[0].n);
  }
  return path.join(__dirname, 'index.html');
}
const INDEX_FILE = findIndex();
// Игра держится в памяти уже сжатой: страница в несколько раз легче и открывается быстрее
const GAME = { v: '', tag: '', raw: null, gz: null, br: null };
try {
  GAME.raw = fs.readFileSync(INDEX_FILE); GAME.v = (/const BUILD = '([^']{1,40})'/.exec(GAME.raw.toString('utf8')) || [])[1] || ''; GAME.tag = '"' + crypto.createHash('sha1').update(GAME.raw).digest('hex').slice(0, 20) + '"';
  zlib.gzip(GAME.raw, { level: 9 }, (e, b) => { if (!e) GAME.gz = b; });
  zlib.brotliCompress(GAME.raw, { params: { [zlib.constants.BROTLI_PARAM_QUALITY]: 9, [zlib.constants.BROTLI_PARAM_SIZE_HINT]: GAME.raw.length } }, (e, b) => { if (!e) GAME.br = b; });
} catch (e) { console.error('Не найден файл игры index_N.html:', e.message); }

// ---------- Игра как приложение: иконка на экране и быстрый запуск ----------
const MANIFEST = JSON.stringify({ name: 'Головолом 3D', short_name: 'Головолом', description: 'Лабиринты, паркур и боссы. 100 уровней.', lang: 'ru', id: '/', start_url: '/?app=1', scope: '/', display: 'fullscreen', display_override: ['fullscreen', 'standalone'], orientation: 'any', background_color: '#0b1026', theme_color: '#0b1026', categories: ['games'],
  icons: [{ src: '/icon-192.png', sizes: '192x192', type: 'image/png', purpose: 'any' }, { src: '/icon-512.png', sizes: '512x512', type: 'image/png', purpose: 'any' }, { src: '/icon-512.png', sizes: '512x512', type: 'image/png', purpose: 'maskable' }] });
// Сохраняет последнюю версию игры на устройстве. Сервер отвечает: берём свежую. Сервер спит или нет интернета: открываем сохранённую.
const SW = `const C = 'golovolom-app-1';
self.addEventListener('install', (e) => { self.skipWaiting(); e.waitUntil(fresh().catch(() => {})); });
self.addEventListener('activate', (e) => { e.waitUntil((async () => { for (const k of await caches.keys()) if (k !== C) await caches.delete(k); await self.clients.claim(); })()); });
async function fresh() { const r = await fetch('/', { cache: 'no-cache' }); if (r.ok && r.headers.get('x-golovolom')) { const c = await caches.open(C); await c.put('/', r.clone()); return r; } throw new Error('not the game'); }
async function page() {
  const c = await caches.open(C), hit = await c.match('/'), net = fresh(); if (!hit) return net.catch(() => fetch('/'));
  return Promise.race([net.catch(() => hit), new Promise((ok) => setTimeout(() => ok(hit), 2500))]);
}
async function file(q) { const c = await caches.open(C), hit = await c.match(q); if (hit) return hit; const r = await fetch(q); if (r.ok || r.type === 'opaque') c.put(q, r.clone()); return r; }
self.addEventListener('fetch', (e) => {
  const q = e.request, u = new URL(q.url); if (q.method !== 'GET') return;
  if (q.mode === 'navigate' && u.origin === location.origin) { if (u.pathname === '/' || u.pathname === '/index.html') e.respondWith(page()); return; }
  if (/^https:\\/\\/fonts\\.(googleapis|gstatic)\\.com$/.test(u.origin) || (u.origin === location.origin && /^\\/icon-\\d+\\.png$/.test(u.pathname))) e.respondWith(file(q));
});
`;
function serveStatic(req, res, pathname) {
  if (pathname === '/' || pathname === '/index.html') {
    if (!GAME.raw) { res.writeHead(404); return res.end('index.html not found'); }
    const H = { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache', ETag: GAME.tag, Vary: 'Accept-Encoding', 'X-Golovolom': '1' }, inm = String(req.headers['if-none-match'] || '').replace(/^W\//, '');
    if (inm && inm === GAME.tag) { res.writeHead(304, H); return res.end(); }
    const enc = String(req.headers['accept-encoding'] || ''); let body = GAME.raw; if (GAME.br && /\bbr\b/.test(enc)) { body = GAME.br; H['Content-Encoding'] = 'br'; } else if (GAME.gz && /\bgzip\b/.test(enc)) { body = GAME.gz; H['Content-Encoding'] = 'gzip'; }
    H['Content-Length'] = body.length; res.writeHead(200, H); return res.end(req.method === 'HEAD' ? undefined : body);
  }
  const own = { '/sw.js': ['text/javascript; charset=utf-8', SW, 'no-cache'], '/manifest.webmanifest': ['application/manifest+json; charset=utf-8', MANIFEST, 'no-cache'], '/icon-192.png': ['image/png', ICON192, 'public, max-age=604800'], '/icon-512.png': ['image/png', ICON512, 'public, max-age=604800'], '/favicon.ico': ['image/png', ICON192, 'public, max-age=604800'] }[pathname];
  if (own) { res.writeHead(200, { 'Content-Type': own[0], 'Cache-Control': own[2] }); return res.end(own[1]); }
  // остальные файлы — только из public/ (если папка есть)
  const file = path.normalize(path.join(PUBLIC_DIR, decodeURIComponent(pathname)));
  if (!file.startsWith(PUBLIC_DIR + path.sep)) { res.writeHead(404); return res.end('Not found'); }
  fs.readFile(file, (err, buf) => {
    if (err) { res.writeHead(404); return res.end('Not found'); }
    res.writeHead(200, { 'Content-Type': MIME[path.extname(file)] || 'application/octet-stream' });
    res.end(buf);
  });
}

http.createServer(async (req, res) => {
  try {
    const pathname = new URL(req.url, 'http://x').pathname;
    if (pathname.startsWith('/api/')) return await handleApi(req, res, pathname);
    if (req.method !== 'GET' && req.method !== 'HEAD') { res.writeHead(405); return res.end(); }
    serveStatic(req, res, pathname);
  } catch (e) {
    if (!res.headersSent) send(res, e.status || 500, { error: e.status ? 'Некорректный запрос.' : 'Ошибка сервера.' });
    if (!e.status) console.error(e);
  }
}).listen(PORT, () => { console.log(`Головолом 3D: http://localhost:${PORT}`); if (KV_ON) kvLoad(); else console.log('Постоянное хранилище не настроено: аккаунты пропадут при перезапуске.'); });
