// Головолом 3D — сервер. Без внешних зависимостей, нужен только Node.js 18+.
// Запуск: node server.js   (по умолчанию http://localhost:3000)
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = Number(process.env.PORT) || 3000;
const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data');
const DB_FILE = path.join(DATA_DIR, 'db.json');
const PUBLIC_DIR = path.join(__dirname, 'public');
const MAX_BODY = 256 * 1024;                    // максимум 256 КБ на запрос
const TOKEN_TTL = 1000 * 60 * 60 * 24 * 90;     // токен живёт 90 дней
const MAX_LEVEL = 100;
const MAX_SCORE = 50_000_000;

// Админ: логин Lukmen. Пароль задаётся ТОЛЬКО в настройках хостинга (ADMIN_PASSWORD), в коде его нет.
// Пока ADMIN_PASSWORD не задан, админа на сервере нет ни у кого.
const ADMIN_LOGIN = String(process.env.ADMIN_LOGIN || 'Lukmen').trim().toLowerCase();
const ADMIN_PASSWORD = process.env.ADMIN_PASSWORD || '';
let control = {};
const modUid = new Map(), modGift = new Map(); // младшие админы: кто сейчас в игре и когда дарил
const isMod = (key) => !!(db.users[key] && db.users[key].mod);
const isAdmin = (key) => !!ADMIN_PASSWORD && key === ADMIN_LOGIN && !!db.users[key] && checkPassword(ADMIN_PASSWORD, db.users[key]);
const sameText = (a, b) => crypto.timingSafeEqual(crypto.createHash('sha256').update(a).digest(), crypto.createHash('sha256').update(b).digest());

fs.mkdirSync(DATA_DIR, { recursive: true });

// ---------- «База данных» в одном JSON-файле ----------
let db = { users: {}, sessions: {} };
try { db = Object.assign(db, JSON.parse(fs.readFileSync(DB_FILE, 'utf8'))); } catch {}
let saveTimer = null;
function persist() {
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
process.on('SIGINT', () => { flushSync(); process.exit(0); });
process.on('SIGTERM', () => { flushSync(); process.exit(0); });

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
function createSession(key) {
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
const roomMax = (code) => (/^world\d+$/.test(code) ? 14 : ROOM_MAX); // общий мир вместительнее личных комнат
function pickWorld() { // самый людный мир, где ещё есть место
  let best = '', n = 0; for (const [c, r] of rooms) if (/^world\d+$/.test(c) && r.size < 12 && r.size > n) { best = c; n = r.size; }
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
    l: Math.max(0, Math.min(99, Math.floor(fnum(b.l)))),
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
    const client = { res, state: null };
    room.set(peer, client);
    sse(res, 'admin', { ...control, ab: control.ab && control.ab.until > Date.now() ? { id: control.ab.id, left: control.ab.until - Date.now() } : { id: '', left: 0 } });
    sse(res, 'snapshot', [...room].filter(([id, c]) => id !== peer && c.state).map(([id, c]) => ({ peer: id, state: c.state })));
    const hb = setInterval(() => { try { res.write(': hb\n\n'); } catch {} }, 20000);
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
      client.state = cleanState(b.state);
      broadcast(room, b.peer, 'state', { peer: b.peer, state: client.state });
      send(res, 200, { ok: true });
    });
  }
  return send(res, 405, { error: 'Метод не поддерживается.' });
}

// ---------- API ----------
async function handleApi(req, res, pathname) {
  if (req.method === 'OPTIONS') return send(res, 204, {});
  const ip = req.socket.remoteAddress || '?';

  if (pathname === '/api/world' && req.method === 'GET') return send(res, 200, { code: pickWorld() });
  if (pathname.startsWith('/api/room/')) return handleRoom(req, res, pathname);

  if (pathname === '/api/health') return send(res, 200, { ok: true, time: Date.now() });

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

  if (pathname === '/api/admin' && req.method === 'POST') {
    const key = authUser(req);
    const boss = !!key && isAdmin(key), mod = !!key && !boss && isMod(key);
    if (!boss && !mod) return send(res, 403, { error: 'Нет прав.' });
    const b = await readJson(req), str = (v, n) => String(v == null ? '' : v).slice(0, n);
    if (mod && (b.mod !== undefined || b.mods || b.delscore !== undefined || b.ab || b.ev !== undefined || (b.cmd && ['relic', 'win', 'role'].includes(b.cmd.type)))) return send(res, 403, { error: 'Это может только главный админ.' });
    if (boss && typeof b.delscore === 'string') { const u = db.users[userKey(b.delscore)]; if (u) { u.best = null; persist(); } return send(res, 200, { ok: true }); }
    if (b.stats) { let online = 0; for (const r of rooms.values()) online += r.size; return send(res, 200, { users: Object.keys(db.users).length, rooms: rooms.size, online }); }
    if (boss && b.mods) return send(res, 200, { mods: Object.values(db.users).filter(u => u.mod).map(u => u.name) });
    if (boss && typeof b.mod === 'string') { // выдать или забрать права младшего админа
      const k = userKey(b.mod), u = db.users[k]; if (!u) return send(res, 404, { error: 'Такого аккаунта нет. Пусть игрок сначала его создаст.' });
      if (k === key) return send(res, 400, { error: 'Вы и так главный админ.' });
      if (b.on) u.mod = true; else { delete u.mod; const id = modUid.get(k); if (id) { control.stars = (control.stars || []).filter(x => x !== id); modUid.delete(k); for (const room of rooms.values()) broadcast(room, null, 'admin', { stars: control.stars }); } }
      persist(); return send(res, 200, { ok: true, name: u.name });
    }
    const out = {}, uid = str(b.adm, 12), TYPES = boss ? ['gift', 'heal', 'jump', 'party', 'relic', 'win', 'role'] : ['gift', 'heal', 'jump', 'party'];
    if (b.cmd && typeof b.cmd === 'object' && TYPES.includes(b.cmd.type)) {
      const c = out.cmd = { type: b.cmd.type, to: str(b.cmd.to, 12), n: Math.max(0, Math.min(boss ? 5000 : 50, Number(b.cmd.n) || 0)), id: str(b.cmd.id, 12), t: Date.now() };
      if (boss) { if (b.cmd.r) c.r = str(b.cmd.r, 8); if (b.cmd.no) c.no = int(b.cmd.no, 1, 999); if (b.cmd.nm) c.nm = str(b.cmd.nm, 16); } else c.m = 1;
      if (mod && c.type === 'gift') { const last = modGift.get(key) || 0; if (Date.now() - last < 30000) return send(res, 429, { error: 'Дарить можно раз в 30 секунд.' }); modGift.set(key, Date.now()); }
    }
    if (typeof b.msg === 'string' && b.nid) Object.assign(out, { msg: (mod ? '⭐ ' : '') + b.msg.slice(0, 140), nid: str(b.nid, 12), nt: Date.now() });
    if (Array.isArray(b.kick)) out.kick = b.kick.slice(0, 8).map(x => str(x, 12)).filter(x => boss || (x !== control.adm && !(control.stars || []).includes(x)));
    if (boss) {
      if (typeof b.ev === 'number') control.ev = out.ev = b.ev;
      if (b.ab && typeof b.ab === 'object') { const left = Math.max(0, Math.min(900000, Number(b.ab.until) - Date.now() || 0)); control.ab = { id: str(b.ab.id, 12), until: Date.now() + left }; out.ab = { id: control.ab.id, left }; }
      if (uid) control.adm = out.adm = uid;
    } else if (uid) { modUid.set(key, uid); control.stars = [...new Set(modUid.values())]; out.stars = control.stars; }
    for (const room of rooms.values()) broadcast(room, null, 'admin', out);
    return send(res, 200, { ok: true });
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
    const list = Object.values(db.users)
      .filter(u => u.best)
      .map(u => ({ name: u.name, level: u.best.level, fragments: u.best.fragments, score: u.best.score }))
      .sort((a, b) => b.score - a.score || b.level - a.level)
      .slice(0, 20);
    return send(res, 200, { list });
  }

  return send(res, 404, { error: 'Не найдено.' });
}

// ---------- Раздача самой игры ----------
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
function serveStatic(req, res, pathname) {
  if (pathname === '/' || pathname === '/index.html') {
    return fs.readFile(INDEX_FILE, (err, buf) => {
      if (err) { res.writeHead(404); return res.end('index.html not found'); }
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
      res.end(buf);
    });
  }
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
}).listen(PORT, () => console.log(`Головолом 3D: http://localhost:${PORT}`));
