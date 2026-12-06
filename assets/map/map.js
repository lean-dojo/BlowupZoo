/* The map of the stack: the script of docs/map/index.html (scripts/site/map.py writes the page).

   What it draws. Every folder, file and declaration of the four repositories is a circle at a place that
   the builder computed; the script only moves the view and decides what is large enough to be drawn.
   The data come in two ways. The block of JSON in the page (`SITE`) has what the ladder and the proofs
   in words say. The tiles
   are style sheets in data/: each sets one custom property of the element #bzm-data to the base64 text
   of a gzipped JSON text, and the script adds the sheet, reads the property and removes the sheet. A page
   may do this both on a server and when it is opened from a folder, where it may not fetch a file.

   Numbers. Folders are numbered so that a folder comes before what it holds, files so that the files of
   a folder follow each other, declarations by file and line. A node of the graph of uses is a
   declaration or, with a number from the count of the declarations on, a generated constant that
   several declarations share. An edge is a meaning edge (the use is in a statement or in a definition)
   or a proof edge.

   Hand-written, no dependency, no build step. It is tested in a browser on pages opened as files. */
(function () {
'use strict';
const $ = (id) => document.getElementById(id);
const SITE = JSON.parse($('bzm-site').textContent);
const UP = '../';                               // from the page to the root of the site
if (document.documentElement.classList.contains('bzm-embedded')) {
  document.addEventListener('click', (event) => {
    const link = event.target.closest?.('a[href]');
    if (link && !link.target && !link.getAttribute('href').startsWith('#')) link.target = '_parent';
  }, true);
}
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const fmt = (n) => Number(n).toLocaleString('en-US');
const counted = (n, one, many) => fmt(n) + ' ' + (n === 1 ? one : many);       // a number with its noun: 1 file, 2 files
const plain = (h) => { const d = document.createElement('div'); d.innerHTML = h; return d.textContent; };
// A text of the data as HTML: SITE.html holds the texts whose formulas are typeset (math.js), the rest is escaped.
const rich = (t) => (SITE.html && Object.prototype.hasOwnProperty.call(SITE.html, t) ? SITE.html[t] : esc(t));
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));

// ---------- the tiles ----------
const carrier = $('bzm-data');
const tiles = new Map();                        // name -> a promise of its value
let loading = 0, failed = 0;
function unpack(text) {
  let s = text.trim();
  if ((s[0] === "'" || s[0] === '"') && s[s.length - 1] === s[0]) s = s.slice(1, -1);
  const bin = atob(s.replace(/-/g, '+').replace(/_/g, '/'));
  const bytes = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
  const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'));
  return new Response(stream).text().then(JSON.parse);
}
function tile(name) {
  let p = tiles.get(name);
  if (p) return p;
  loading++; status();
  p = new Promise((resolve, reject) => {
    const link = document.createElement('link');
    link.rel = 'stylesheet';
    link.href = 'data/' + name + '.css' + (SITE.stamp ? '?v=' + SITE.stamp : '');     // a new measurement is not read from a cache of the old one
    link.onload = () => {
      const text = getComputedStyle(carrier).getPropertyValue('--' + name);
      link.remove();
      if (!text) { reject(new Error('the tile ' + name + ' is empty')); return; }
      unpack(text).then(resolve, reject);
    };
    link.onerror = () => { link.remove(); reject(new Error('the tile ' + name + ' did not load')); };
    document.head.appendChild(link);
  }).then((value) => { loading--; status(); return value; },
          (error) => { loading--; failed++; tiles.delete(name); status(); console.error(error); throw error; });
  tiles.set(name, p);
  return p;
}
const recent = [];                              // the tiles of text that are kept: the last ones that were read
function forget(name) { tiles.delete(name); }   // a tile whose value has been taken over, or a text that was read long ago
function textTile(k) {                              // a tile of text; only the last twelve stay in memory
  const name = 't' + k, at = recent.indexOf(name);
  if (at >= 0) recent.splice(at, 1);
  recent.push(name);
  while (recent.length > 12) forget(recent.shift());
  return tile(name);
}
function status(words) {
  const el = $('status');
  if (!el) return;
  const text = words || (loading ? 'Loading ' + loading + (loading > 1 ? ' parts' : ' part') + ' of the map'
    : failed ? 'A part of the map did not load' : '');
  el.textContent = text;
  el.hidden = !text;
}

// ---------- the colours of the page ----------
const COLOUR = {};
const NAMES = ['bg', 'ink', 'ink2', 'warn',
  'bzm-fold', 'bzm-ring', 'bzm-label', 'bzm-halo', 'bzm-none', 'bzm-dim', 'bzm-pde', 'bzm-sym', 'bzm-float', 'bzm-shared', 'bzm-ext',
  'bzm-r0', 'bzm-r1', 'bzm-r2', 'bzm-r3', 'bzm-r4', 'bzm-r5', 'bzm-r6', 'bzm-r7', 'bzm-r8',
  'bzm-a', 'bzm-b', 'bzm-c', 'bzm-d', 'bzm-e', 'bzm-f', 'bzm-two', 'bzm-all', 'bzm-seed', 'bzm-stmt', 'bzm-proof', 'bzm-answer',
  'bzm-broken', 'bzm-obstruction', 'bzm-full', 'bzm-high', 'bzm-half', 'bzm-low', 'bzm-unknown', 'bzm-unaffected'];
let FONT = 'serif', MONO = 'monospace';
function readColours() {
  const style = getComputedStyle(document.body);
  for (const name of NAMES) COLOUR[name] = style.getPropertyValue('--' + name).trim() || '#888888';
  FONT = style.getPropertyValue('--text').trim() || style.fontFamily;
  MONO = style.getPropertyValue('--mono').trim() || 'monospace';
}
function between(at) {                          // the colour of the ramp at a place between two of its steps
  const lo = Math.floor(at), a = COLOUR['bzm-r' + lo], b = COLOUR['bzm-r' + Math.min(8, lo + 1)], f = at - lo, hex = /^#[0-9a-f]{6}$/i;
  if (!hex.test(a) || !hex.test(b)) return f < 0.5 ? a : b;
  let out = '#';
  for (let i = 1; i < 7; i += 2) out += Math.round(parseInt(a.slice(i, i + 2), 16) * (1 - f) + parseInt(b.slice(i, i + 2), 16) * f).toString(16).padStart(2, '0');
  return out;
}

// ---------- the measured map ----------
let S = null;                                   // the skeleton
let NF = 0, NFILE = 0, ND = 0, NN = 0;          // folders, files, declarations, nodes of the graph
let FO;                                         // the folders: columns of the skeleton, as arrays
let DEPTH, KIDS, REPO;                          // of a folder: its depth, its folders, its repository (a number)
let FX, FY, FR, FPAR, FLINES, FD0, FTHM, FDIST, FUSED, FIMP, FCERT, FSECS, FDOC, FGROUP, FNAME, filesReady = false;
let DXA, DYA, DR, DL0, DLN, DKIND, DUSED, DUSES, DDIST, DCERT, DEXT, DLOADED;    // the declarations, filled tile by tile
let DTILE;                                      // the first declaration of each tile of declarations
const dstate = [], dwait = [], names = [];      // per tile: 0 not asked, 1 asked, 2 there; the promise of it; the names, split when needed
let MASK = null;                                // per declaration: the rows of the ladder that reach it, as bits
let GOFF = null, GTGT = null, GM = null, ROFF = null, RSRC = null, RFLAG = null;   // the uses, and who uses
const TEXTS = new Map();                        // a tile of text -> its value
let STRUCT = null;                              // the declaration of a structure -> its record
let README = null, EXT = null;

function column(values, type) { return type.from(values); }
function unruns(pairs, n, type) {
  const out = new type(n);
  let at = 0;
  for (let i = 0; i < pairs.length; i += 2) { out.fill(pairs[i], at, at + pairs[i + 1]); at += pairs[i + 1]; }
  return out;
}
function upper(starts, value) {                 // the last index whose start is at most the value
  let lo = 0, hi = starts.length - 1;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (starts[mid] <= value) lo = mid; else hi = mid - 1; }
  return lo;
}

function useSkeleton(s) {
  S = s;
  FO = s.folders;
  NF = FO.name.length; NFILE = s.counts.files; ND = s.counts.declarations; NN = s.counts.nodes;
  DEPTH = new Int16Array(NF); KIDS = Array.from({ length: NF }, () => []); REPO = new Int16Array(NF).fill(-1);
  for (let i = 1; i < NF; i++) { DEPTH[i] = DEPTH[FO.parent[i]] + 1; KIDS[FO.parent[i]].push(i); }
  s.repos.forEach((repo, at) => { REPO[repo.folder] = at; });
  for (let i = 1; i < NF; i++) if (REPO[i] < 0) REPO[i] = REPO[FO.parent[i]];
  FX = new Float32Array(NFILE); FY = new Float32Array(NFILE); FR = new Float32Array(NFILE);
  FPAR = new Int32Array(NFILE); FLINES = new Int32Array(NFILE); FD0 = new Int32Array(NFILE + 1);
  FTHM = new Int32Array(NFILE); FDIST = new Int16Array(NFILE); FUSED = new Int32Array(NFILE); FIMP = new Int32Array(NFILE);
  FCERT = new Int32Array(NFILE); FSECS = new Float32Array(NFILE); FDOC = new Uint8Array(NFILE); FGROUP = new Int16Array(NFILE);
  FNAME = new Array(NFILE);
  DXA = new Float32Array(ND); DYA = new Float32Array(ND); DR = new Float32Array(ND); DL0 = new Int32Array(ND);
  DLN = new Int32Array(ND); DKIND = new Uint8Array(ND); DUSED = new Int32Array(ND); DUSES = new Int32Array(ND);
  DDIST = new Int16Array(ND); DCERT = new Int32Array(ND); DEXT = new Int32Array(ND); DLOADED = new Uint8Array(ND);
  DTILE = s.tiles.d;
  for (let k = 0; k < DTILE.length - 1; k++) { dstate.push(0); names.push(null); }
}

function loadFiles() {
  const starts = S.tiles.f, jobs = [];
  for (let k = 0; k < starts.length - 1; k++) {
    jobs.push(tile('f' + k).then((t) => {
      const a = t.a, n = t.name.length;
      for (let i = 0; i < n; i++) {
        const f = a + i;
        FNAME[f] = t.name[i]; FPAR[f] = t.par[i]; FX[f] = t.x[i]; FY[f] = t.y[i]; FR[f] = t.r[i]; FLINES[f] = t.lines[i];
        FD0[f] = t.d0[i]; FTHM[f] = t.thm[i]; FDIST[f] = t.dist[i]; FUSED[f] = t.used[i]; FIMP[f] = t.imp[i];
        FCERT[f] = t.cert[i]; FSECS[f] = t.secs[i]; FDOC[f] = t.doc[i]; FGROUP[f] = t.group[i];
      }
      forget('f' + k);
      requestDraw();
    }));
  }
  return Promise.all(jobs).then(() => { FD0[NFILE] = ND; filesReady = true; recolour(); requestDraw(); });
}
const fileOf = (d) => upper(FD0, d);            // of a declaration: its file (the files must be there)
const KINDS = { t: 'theorem', d: 'definition', n: 'instance', m: 'syntax', s: 'structure', c: 'class', i: 'inductive type', o: 'opaque constant',
  a: 'axiom', x: 'declaration' };

function loadDecls(k) {                         // a tile of declarations: places, lines, numbers
  if (dstate[k]) return dwait[k];
  dstate[k] = 1;
  return (dwait[k] = tile('d' + k).then((t) => {
    const a = t.a, n = t.x.length, q = S.q, cert = unruns(t.c, n, Int32Array);
    let f = fileOf(a);
    for (let i = 0; i < n; i++) {
      const d = a + i;
      while (FD0[f + 1] <= d) f++;
      DXA[d] = FX[f] + t.x[i] / q; DYA[d] = FY[f] + t.y[i] / q; DR[d] = Math.max(1, Math.sqrt(t.n[i]));
      DLN[d] = t.n[i]; DL0[d] = t.l[i]; DKIND[d] = t.k.charCodeAt(i); DUSED[d] = t.u[i]; DUSES[d] = t.v[i]; DDIST[d] = t.s[i];
      DCERT[d] = cert[i]; DEXT[d] = t.e[i]; DLOADED[d] = 1;
    }
    dstate[k] = 2;
    forget('d' + k);
    requestDraw();
  }, () => { dstate[k] = 0; }));
}
const tileOfDecl = (d) => upper(DTILE, d);
function loadNames(k) {
  if (names[k]) return Promise.resolve(names[k]);
  return tile('q' + k).then((t) => { if (!names[k]) names[k] = t.n.split('\n'); forget('q' + k); return names[k]; });
}
function nameOf(d) {                            // the name of a declaration, if its tile of names is there
  const k = tileOfDecl(d);
  return names[k] ? names[k][d - DTILE[k]] : null;
}
function needDecl(d) {                          // the place, the numbers and the name of one declaration
  const k = tileOfDecl(d);
  return Promise.all([whenFiles.then(() => loadDecls(k)), loadNames(k)]);
}
function loadMasks() {
  if (MASK) return Promise.resolve(MASK);
  return tile('c0').then((t) => { if (!MASK) MASK = unruns(t.rows, ND, Int32Array); forget('c0'); return MASK; });
}

function loadGraph() {                          // every use, and from it who uses whom
  if (GOFF) return Promise.resolve();
  const jobs = [];
  for (let k = 0; k < DTILE.length - 1; k++) jobs.push(tile('g' + k));
  for (let k = 0; k < S.tiles.gh.length - 1; k++) jobs.push(tile('gh' + k));
  return Promise.all(jobs).then((parts) => {
    if (GOFF) return;
    const off = new Int32Array(NN + 1), mcount = new Int32Array(NN);
    let total = 0;
    for (const t of parts) for (let i = 0; i < t.m.length; i++) { off[t.a + i + 1] = t.m[i] + t.p[i]; mcount[t.a + i] = t.m[i]; total += t.m[i] + t.p[i]; }
    for (let v = 0; v < NN; v++) off[v + 1] += off[v];
    const tgt = new Int32Array(total), rcount = new Int32Array(NN + 1);
    for (const t of parts) {
      let at = 0;
      for (let i = 0; i < t.m.length; i++) {
        const v = t.a + i;
        let w = off[v], last = v;
        for (let j = 0; j < t.m[i]; j++) { last += t.e[at++]; tgt[w++] = last; rcount[last + 1]++; }
        last = v;
        for (let j = 0; j < t.p[i]; j++) { last += t.e[at++]; tgt[w++] = last; rcount[last + 1]++; }
      }
    }
    for (let v = 0; v < NN; v++) rcount[v + 1] += rcount[v];
    const rsrc = new Int32Array(total), rflag = new Uint8Array(total), fill = rcount.slice(0, NN);
    for (let v = 0; v < NN; v++) {
      for (let e = off[v]; e < off[v + 1]; e++) { const at = fill[tgt[e]]++; rsrc[at] = v; rflag[at] = e - off[v] < mcount[v] ? 1 : 0; }
    }
    GOFF = off; GTGT = tgt; GM = mcount; ROFF = rcount; RSRC = rsrc; RFLAG = rflag;
    for (let k = 0; k < DTILE.length - 1; k++) forget('g' + k);
    for (let k = 0; k < S.tiles.gh.length - 1; k++) forget('gh' + k);
  });
}
function through(list, flags) {                 // declarations behind a list of nodes: a shared constant stands for what it leads to
  const out = new Map(), seen = new Map();
  const walk = (v, flag, back) => {
    if (v < ND) { out.set(v, (out.get(v) || 0) | flag); return; }
    if ((seen.get(v) || 0) >= flag) return;
    seen.set(v, flag);
    if (back) for (let e = ROFF[v]; e < ROFF[v + 1]; e++) walk(RSRC[e], flag & (RFLAG[e] ? 3 : 1), back);
    else for (let e = GOFF[v]; e < GOFF[v + 1]; e++) walk(GTGT[e], flag & (e - GOFF[v] < GM[v] ? 3 : 1), back);
  };
  list.forEach((v, i) => walk(v, flags[i] ? 3 : 1, list.back));
  return out;
}
function usesOf(d) {                            // the declarations that a declaration uses: a map to 3 (meaning) or 1 (proof)
  const list = [], flags = [];
  for (let e = GOFF[d]; e < GOFF[d + 1]; e++) { list.push(GTGT[e]); flags.push(e - GOFF[d] < GM[d]); }
  const found = through(list, flags);
  found.delete(d);
  return found;
}
function usersOf(d) {                           // the declarations that use a declaration
  const list = [], flags = [];
  for (let e = ROFF[d]; e < ROFF[d + 1]; e++) { list.push(RSRC[e]); flags.push(RFLAG[e] === 1); }
  list.back = true;
  const found = through(list, flags);
  found.delete(d);
  return found;
}

function textOf(d) {                            // the source of a declaration
  const k = upper(S.tiles.t, d);
  return textTile(k).then((t) => t.t[d - S.tiles.t[k]]);
}
function docOf(f) {                             // the module docstring of a file
  const k = upper(S.tiles.tf, f);
  return textTile(k).then((t) => t.m[f - S.tiles.tf[k]]);
}
function loadStructures() {
  if (STRUCT) return Promise.resolve(STRUCT);
  const jobs = [];
  for (let k = 0; k < S.tiles.h; k++) jobs.push(tile('h' + k));
  return Promise.all(jobs).then((parts) => {
    STRUCT = new Map();
    for (const t of parts) for (const s of t.s) STRUCT.set(s.d, s);
    return STRUCT;
  });
}
const loadReadme = () => (README ? Promise.resolve(README) : tile('r0').then((t) => (README = t)));
const loadExt = () => (EXT ? Promise.resolve(EXT) : tile('x0').then((t) => (EXT = t)));

// paths, for the address and for the links to the sources
function folderPath(i) { return FO.path[i]; }
function filePath(f) { const p = FO.path[FPAR[f]]; return (p ? p + '/' : '') + FNAME[f] + '.lean'; }
function moduleOf(f) { return filePath(f).slice(0, -5).replace(/\//g, '.'); }
function sourceLink(repo, path, first, last) {
  let url = SITE.links[repo] + path.split('/').map(encodeURIComponent).join('/');
  if (first) url += '#L' + first + (last && last > first ? '-L' + last : '');
  return url;
}
function treeLink(repo, path) { return SITE.links[repo].replace('/blob/', '/tree/') + path.split('/').map(encodeURIComponent).join('/'); }
function fileIn(i, name) {                      // the file of a folder with this name
  for (let f = FO.f0[i]; f < FO.f0[i] + FO.own[i]; f++) if (FNAME[f] === name) return f;
  return -1;
}
function folderAt(repo, path) {
  if (!path) return S.repos[repo] ? S.repos[repo].folder : -1;
  for (let i = 1; i < NF; i++) if (REPO[i] === repo && FO.path[i] === path && (path || FO.parent[i] === 0)) return i;
  return -1;
}

// ---------- the view ----------
const stage = $('stage'), cv = $('cv'), ctx = cv.getContext('2d');
const view = { x: 0, y: 0, k: 1 };              // the point of the world at the middle of the stage, and pixels per unit
let W = 1, H = 1, DPR = 1, dirty = false;
let selected = null, hovered = null;            // { type: 'folder' | 'file' | 'decl' | 'level' | 'ext', id }
const SEE_FOLDER = 6, SEE_FILE = 9, SEE_NAME = 15;      // from these radii on the stage a circle shows what it holds
const KMAX = 70;

let atHome = false;                             // the view is the overview, as `home` left it
function resize() {
  const box = stage.getBoundingClientRect();
  if (Math.abs(box.width - W) < 0.5 && Math.abs(box.height - H) < 0.5 && cv.width) return;
  W = Math.max(1, box.width); H = Math.max(1, box.height); DPR = window.devicePixelRatio || 1;
  cv.width = Math.round(W * DPR); cv.height = Math.round(H * DPR);
  if (atHome && S) home(true); else requestDraw();
}
function requestDraw() {
  if (dirty) return;
  dirty = true;
  requestAnimationFrame(() => { dirty = false; draw(); });
}
let STACK = null;                               // the box around the repositories
function stackBox() {
  let x0 = S.ext.x - S.ext.r, x1 = S.ext.x + S.ext.r, y0 = S.ext.y - S.ext.r, y1 = S.ext.y + S.ext.r;
  for (const i of KIDS[0]) { x0 = Math.min(x0, FO.x[i] - FO.r[i]); x1 = Math.max(x1, FO.x[i] + FO.r[i]); y0 = Math.min(y0, FO.y[i] - FO.r[i]); y1 = Math.max(y1, FO.y[i] + FO.r[i]); }
  return { x0: x0, x1: x1, y0: y0, y1: y1 };
}
function bounds() {                             // what the overview shows: the four repositories
  const b = STACK;
  return { x: (b.x0 + b.x1) / 2, y: (b.y0 + b.y1) / 2, w: b.x1 - b.x0, h: b.y1 - b.y0 };
}
function fitOf(x, y, w, h, pad) {
  return { x: x, y: y, k: clamp(Math.min(W / (w * pad), H / (h * pad)), 1e-4, KMAX) };
}
const kmin = () => { const b = bounds(); return 0.5 * Math.min(W / b.w, H / b.h); };

let flight = null;
function flyTo(target, now) {
  target.k = clamp(target.k, kmin(), KMAX); atHome = false;
  if (now || matchMedia('(prefers-reduced-motion: reduce)').matches) { Object.assign(view, target); flight = null; requestDraw(); writeHash(); return; }
  const from = { x: view.x, y: view.y, k: view.k }, t0 = performance.now(), T = 520;
  flight = target;
  const step = (t) => {
    if (flight !== target) return;
    const u = clamp((t - t0) / T, 0, 1), e = u < 0.5 ? 4 * u * u * u : 1 - Math.pow(-2 * u + 2, 3) / 2;
    const k = Math.exp(Math.log(from.k) + (Math.log(target.k) - Math.log(from.k)) * e);
    // move so that the way on the stage is straight: weigh the place by the zoom
    const w = from.k === target.k ? e : (1 / from.k - 1 / k) / (1 / from.k - 1 / target.k);
    view.k = k; view.x = from.x + (target.x - from.x) * w; view.y = from.y + (target.y - from.y) * w;
    draw();
    if (u < 1) requestAnimationFrame(step); else { flight = null; writeHash(); }
  };
  requestAnimationFrame(step);
}
function home(now) { const b = bounds(); flyTo(fitOf(b.x, b.y, b.w, b.h, 1.05), now); atHome = true; }
function circleOf(node) {                       // the circle of a node of the map
  if (!node) return null;
  if (node.type === 'folder') return { x: FO.x[node.id], y: FO.y[node.id], r: FO.r[node.id] };
  if (node.type === 'file') return { x: FX[node.id], y: FY[node.id], r: FR[node.id] };
  if (node.type === 'decl') return DLOADED[node.id] ? { x: DXA[node.id], y: DYA[node.id], r: DR[node.id] } : circleOf({ type: 'file', id: fileOf(node.id) });
  if (node.type === 'level') {                  // a level of the ladder: the circle around the folders of its rows
    const at = SITE.levels[node.id].rows.map((r) => SITE.rows[r].fid).filter((i) => i != null);
    if (!at.length) return null;
    let x = 0, y = 0, r = 0;
    for (const i of at) { x += FO.x[i] / at.length; y += FO.y[i] / at.length; }
    for (const i of at) r = Math.max(r, Math.hypot(FO.x[i] - x, FO.y[i] - y) + FO.r[i]);
    return { x: x, y: y, r: r };
  }
  return { x: S.ext.x, y: S.ext.y, r: S.ext.r };
}
function focus(node, now) {                     // bring a node to the middle, with room around it
  const c = circleOf(node);
  if (!c) return;
  const pad = node.type === 'decl' ? 5 : node.type === 'file' ? 1.5 : 1.12;
  let room = W;
  const panel = $('panel');
  if (panel && !panel.hidden && W > 760) room = W;      // the panel stands beside the stage, not over it
  flyTo(fitOf(c.x, c.y, 2 * c.r, 2 * c.r, pad), now);
}

// ---------- drawing ----------
const PAL = [];                                 // the colours by number; filled by `palette` (see the colours)
let FOLDC, FILEC;                               // the colour of each folder and file under the present choice
let fills, tints, depthFill, ringPath, dashPath, labels, pins, marks;
let LINKS = null;                               // of the chosen declaration or file: what it uses and what uses it, for the lines
function disc(path, x, y, r) { path.moveTo(x + r, y); path.arc(x, y, r, 0, 6.2832); }
function bucket(c) { let p = fills.get(c); if (!p) fills.set(c, p = new Path2D()); return p; }
function tint(c) { let p = tints.get(c); if (!p) tints.set(c, p = new Path2D()); return p; }
function label(text, x, y, size, weight, width, mono) { labels.push({ text: text, x: x, y: y, size: size, weight: weight, width: width, mono: mono }); }

function drawFolder(i, ox, oy, k) {
  const x = FO.x[i] * k + ox, y = FO.y[i] * k + oy, r = FO.r[i] * k;
  if (x + r < 0 || y + r < 0 || x - r > W || y - r > H || r < 0.5) return;
  if (i && (r < SEE_FOLDER || (!filesReady && !KIDS[i].length))) {       // too small to show what it holds, or its files are not there yet
    disc(bucket(FOLDC[i]), x, y, r);
    if (CONDITIONAL[i] && r > 3) disc(dashPath, x, y, r);
    return;
  }
  if (i) {
    disc(depthFill[Math.min(DEPTH[i], depthFill.length - 1)], x, y, r);
    disc(CONDITIONAL[i] ? dashPath : ringPath, x, y, r);
    if (r >= 34) label(FO.name[i], x, y - r + clamp(r * 0.13, 11, 19) * 0.95 + 3, clamp(r * 0.13, 11, 19), DEPTH[i] <= 2 ? 700 : 600, 1.5 * r);
  }
  const kids = KIDS[i];
  for (let j = 0; j < kids.length; j++) drawFolder(kids[j], ox, oy, k);
  const a = FO.f0[i], b = filesReady ? a + FO.own[i] : a;
  for (let f = a; f < b; f++) {
    const fx = FX[f] * k + ox, fy = FY[f] * k + oy, fr = FR[f] * k;
    if (fx + fr < 0 || fy + fr < 0 || fx - fr > W || fy - fr > H || fr < 0.45) continue;
    const d0 = FD0[f], d1 = FD0[f + 1];
    let open = fr >= SEE_FILE && d1 > d0;
    if (open) {
      const t = tileOfDecl(d0);
      if (dstate[t] !== 2) { open = false; if (!dstate[t]) loadDecls(t); }
      if (fr >= SEE_NAME * 1.6 && !names[t]) loadNames(t).then(requestDraw);
    }
    if (!open) {
      disc(bucket(FILEC[f]), fx, fy, fr);
      if (fr >= 26) label(FNAME[f], fx, fy, clamp(fr * 0.24, 10, 15), 600, 1.7 * fr);
      continue;
    }
    disc(tint(FILEC[f]), fx, fy, fr);
    disc(ringPath, fx, fy, fr);
    if (fr >= 40) label(FNAME[f], fx, fy - fr + clamp(fr * 0.11, 10, 15) + 2, clamp(fr * 0.11, 10, 15), 600, 1.3 * fr);
    const nm = names[tileOfDecl(d0)], base = DTILE[tileOfDecl(d0)];
    for (let d = d0; d < d1; d++) {
      const dr = DR[d] * k;
      if (dr < 0.35) continue;
      const dx = DXA[d] * k + ox, dy = DYA[d] * k + oy;
      if (dx + dr < 0 || dy + dr < 0 || dx - dr > W || dy - dr > H) continue;
      disc(bucket(declColour(d, f)), dx, dy, dr);
      if (ANSWERS && ANSWERS.has(d)) pins.push(dx, dy, Math.max(dr, 3.5));
      if (MARKS && dr < 2.5 && OV[d] && OV[d] !== QUIET) marks.push(dx, dy, dr, OVC[OV[d]] & 255);
      if (dr >= SEE_NAME && nm) { const full = nm[d - base]; label(full.slice(full.lastIndexOf('.') + 1), dx, dy, clamp(dr * 0.3, 9, 14), 400, 1.85 * dr, true); }
    }
  }
}

function draw() {
  if (!S) return;
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
  ctx.fillStyle = COLOUR.bg; ctx.fillRect(0, 0, W, H);
  const k = view.k, ox = W / 2 - view.x * k, oy = H / 2 - view.y * k;
  fills = new Map(); tints = new Map(); labels = []; pins = []; marks = [];
  depthFill = []; for (let j = 0; j < 12; j++) depthFill.push(new Path2D());
  ringPath = new Path2D(); dashPath = new Path2D();
  drawFolder(0, ox, oy, k);
  // Mathlib, Lean and the other packages: one circle without parts
  const ex = S.ext.x * k + ox, ey = S.ext.y * k + oy, er = S.ext.r * k;
  if (er >= 0.5) { disc(bucket(P.EXT), ex, ey, er); if (er >= 30) label('Mathlib and Lean', ex, ey, clamp(er * 0.17, 10, 17), 600, 1.8 * er); }
  ctx.fillStyle = COLOUR['bzm-fold'];
  for (const path of depthFill) ctx.fill(path);
  ctx.globalAlpha = 0.17;
  for (const [c, path] of tints) { ctx.fillStyle = PAL[c & 255]; ctx.fill(path); }
  for (const [c, path] of fills) { ctx.globalAlpha = c >= LIGHT ? 0.5 : 1; ctx.fillStyle = PAL[c & 255]; ctx.fill(path); }
  ctx.globalAlpha = 1;
  ctx.lineWidth = 1; ctx.strokeStyle = COLOUR['bzm-ring']; ctx.stroke(ringPath);
  ctx.setLineDash([5, 4]); ctx.lineWidth = 1.6; ctx.strokeStyle = COLOUR.warn; ctx.stroke(dashPath); ctx.setLineDash([]);
  drawMarks(ox, oy, k);
  drawLabels();
  crumbs();
}

function drawMarks(ox, oy, k) {                 // the pins of the answers, the rings of a small change, the lines of what is chosen, and what is chosen
  const ring = (node, width, colour) => {
    const c = circleOf(node);
    if (!c) return;
    ctx.beginPath(); ctx.arc(c.x * k + ox, c.y * k + oy, Math.max(c.r * k, 2.5) + width, 0, 6.2832);
    ctx.lineWidth = width; ctx.strokeStyle = colour; ctx.stroke();
  };
  if (ANSWERS && filesReady) {                    // the answers of a question: a pin on its file where the declaration is too small
    ctx.strokeStyle = COLOUR['bzm-answer']; ctx.lineWidth = 2;
    const seenFile = new Set();
    for (const d of ANSWERS) {
      const f = fileOf(d);
      if (FR[f] * k >= SEE_FILE && DLOADED[d]) continue;
      if (seenFile.has(f)) continue;
      seenFile.add(f);
      const x = FX[f] * k + ox, y = FY[f] * k + oy;
      if (x < -9 || y < -9 || x > W + 9 || y > H + 9) continue;
      ctx.beginPath(); ctx.arc(x, y, Math.max(FR[f] * k, 4), 0, 6.2832); ctx.stroke();
    }
    for (let j = 0; j < pins.length; j += 3) { ctx.beginPath(); ctx.arc(pins[j], pins[j + 1], pins[j + 2] + 1.5, 0, 6.2832); ctx.stroke(); }
  }
  if (MARKS && OV) {                              // a change that touches few declarations: a ring on each file that is too small to be seen
    ctx.lineWidth = 2;
    for (const f of MARKS) {
      const r = FR[f] * k;
      if (r >= 3.5) continue;                     // large enough: its colour shows, and when it is open its declarations have the rings below
      const x = FX[f] * k + ox, y = FY[f] * k + oy;
      if (x < -9 || y < -9 || x > W + 9 || y > H + 9) continue;
      ctx.strokeStyle = PAL[FILEC[f] & 255];
      ctx.beginPath(); ctx.arc(x, y, Math.max(r, 3) + 2, 0, 6.2832); ctx.stroke();
    }
    for (let j = 0; j < marks.length; j += 4) { ctx.strokeStyle = PAL[marks[j + 3]]; ctx.beginPath(); ctx.arc(marks[j], marks[j + 1], Math.max(marks[j + 2], 2) + 2, 0, 6.2832); ctx.stroke(); }
  }
  if (hovered && !(selected && hovered.type === selected.type && hovered.id === selected.id)) ring(hovered, 1.5, COLOUR.ink2);
  if (LINKS && selected && selected.type === LINKS.type && selected.id === LINKS.id) {      // what the chosen circle uses, and what uses it
    const from = circleOf(selected), fx = from.x * k + ox, fy = from.y * k + oy, fr = from.r * k;
    const lines = (list) => {                     // from rim to rim, and the rim of each circle at the other end
      const seen = new Set();
      ctx.beginPath();
      for (const id of list) {
        const c = circleOf({ type: LINKS.type, id: id }), x = c.x * k + ox, y = c.y * k + oy, r = Math.max(c.r * k, 2), key = Math.round(x) + ',' + Math.round(y);
        if (seen.has(key)) continue;
        seen.add(key);
        const dx = x - fx, dy = y - fy, far = Math.hypot(dx, dy);
        if (far > fr + r) { ctx.moveTo(fx + dx / far * fr, fy + dy / far * fr); ctx.lineTo(x - dx / far * r, y - dy / far * r); }
        ctx.moveTo(x + r, y); ctx.arc(x, y, r, 0, 6.2832);
      }
      ctx.stroke();
    };
    ctx.strokeStyle = COLOUR.ink; ctx.lineWidth = 1; ctx.globalAlpha = 0.5;
    lines(LINKS.uses);
    ctx.setLineDash([4, 4]); lines(LINKS.users); ctx.setLineDash([]);
    ctx.globalAlpha = 1;
  }
  if (selected && selected.type === 'level') { for (const r of SITE.levels[selected.id].rows) if (SITE.rows[r].fid != null) ring({ type: 'folder', id: SITE.rows[r].fid }, 2.5, COLOUR.ink); }
  else if (selected) ring(selected, 2.5, COLOUR.ink);
}

function drawLabels() {
  labels.sort((a, b) => b.size * 4 + b.weight / 100 - (a.size * 4 + a.weight / 100));
  const taken = [];
  ctx.textAlign = 'center'; ctx.textBaseline = 'middle'; ctx.lineJoin = 'round';
  for (const it of labels) {
    ctx.font = it.weight + ' ' + it.size.toFixed(1) + 'px ' + (it.mono ? MONO : FONT);
    let text = it.text, w = ctx.measureText(text).width;
    if (w > it.width) {
      const keep = Math.floor(text.length * it.width / w) - 1;
      if (keep < 3) continue;
      text = text.slice(0, keep) + '\u2026'; w = ctx.measureText(text).width;
    }
    const x0 = it.x - w / 2 - 2, y0 = it.y - it.size * 0.6, x1 = it.x + w / 2 + 2, y1 = it.y + it.size * 0.6;
    if (x1 < 0 || y1 < 0 || x0 > W || y0 > H) continue;
    let free = true;
    for (let j = 0; j < taken.length; j += 4) if (x0 < taken[j + 2] && x1 > taken[j] && y0 < taken[j + 3] && y1 > taken[j + 1]) { free = false; break; }
    if (!free) continue;
    taken.push(x0, y0, x1, y1);
    ctx.lineWidth = 3; ctx.strokeStyle = COLOUR['bzm-halo']; ctx.strokeText(text, it.x, it.y);
    ctx.fillStyle = COLOUR['bzm-label']; ctx.fillText(text, it.x, it.y);
  }
}

// ---------- what is under a point ----------
function pick(px, py) {
  const k = view.k, wx = (px - W / 2) / k + view.x, wy = (py - H / 2) / k + view.y;
  const inside = (x, y, r) => (wx - x) * (wx - x) + (wy - y) * (wy - y) <= r * r;
  if (inside(S.ext.x, S.ext.y, S.ext.r)) return { type: 'ext', id: 0 };
  let i = 0;
  for (;;) {
    let next = -1;
    for (const kid of KIDS[i]) if (inside(FO.x[kid], FO.y[kid], FO.r[kid])) { next = kid; break; }
    if (next < 0) break;
    i = next;
    if (FO.r[i] * k < SEE_FOLDER || (!filesReady && !KIDS[i].length)) return { type: 'folder', id: i };
  }
  if (!filesReady) return i ? { type: 'folder', id: i } : null;
  for (let f = FO.f0[i]; f < FO.f0[i] + FO.own[i]; f++) {
    if (!inside(FX[f], FY[f], FR[f])) continue;
    if (FR[f] * k >= SEE_FILE && FD0[f + 1] > FD0[f] && dstate[tileOfDecl(FD0[f])] === 2) {
      for (let d = FD0[f]; d < FD0[f + 1]; d++) if (DR[d] * k >= 2 && inside(DXA[d], DYA[d], DR[d])) return { type: 'decl', id: d };
    }
    return { type: 'file', id: f };
  }
  return i ? { type: 'folder', id: i } : null;
}
function parentOf(node) {
  if (!node) return null;
  if (node.type === 'decl') return { type: 'file', id: fileOf(node.id) };
  if (node.type === 'file') return { type: 'folder', id: FPAR[node.id] };
  if (node.type === 'folder') return FO.parent[node.id] > 0 ? { type: 'folder', id: FO.parent[node.id] } : null;
  return null;
}
function titleOf(node) {
  if (node.type === 'folder') return FO.name[node.id];
  if (node.type === 'file') return FNAME[node.id] + '.lean';
  if (node.type === 'decl') return nameOf(node.id) || 'a declaration';
  if (node.type === 'level') return 'Level ' + SITE.levels[node.id].level + ' of the ladder';
  return 'Mathlib, Lean and the other packages';
}
function crumbs() {
  const el = $('crumbs');
  if (!selected) { el.hidden = true; return; }
  const chain = [];
  for (let node = selected; node; node = parentOf(node)) chain.unshift(node);
  if (el.dataset.key === selected.type + selected.id + (nameOf(selected.type === 'decl' ? selected.id : 0) ? 'n' : '')) { el.hidden = false; return; }
  el.dataset.key = selected.type + selected.id + (nameOf(selected.type === 'decl' ? selected.id : 0) ? 'n' : '');
  el.innerHTML = chain.map((node, at) => (at === chain.length - 1 ? '<b>' + esc(titleOf(node)) + '</b>'
    : '<a data-type="' + node.type + '" data-id="' + node.id + '">' + esc(titleOf(node)) + '</a>')).join(' \u203a ');
  el.hidden = false;
}

// ---------- the colours of the circles ----------
const P = {};                                   // the numbers of the colours, by name
function palette() {
  PAL.length = 0;
  const add = (name, key) => { P[name] = PAL.length; PAL.push(COLOUR[key]); };
  add('NONE', 'bzm-none'); add('DIM', 'bzm-dim');
  for (let i = 0; i <= 8; i++) add('R' + i, 'bzm-r' + i);
  // a blue of its own for every level of the ladder, between the steps 1 and 8 of the ramp
  SITE.levels.forEach((level, j) => { P['L' + j] = PAL.length; PAL.push(between(1 + 7 * j / Math.max(1, SITE.levels.length - 1))); });
  add('PDE', 'bzm-pde'); add('SYM', 'bzm-sym'); add('FLOAT', 'bzm-float'); add('SHARED', 'bzm-shared'); add('EXT', 'bzm-ext');
  for (const c of 'abcdef') add(c.toUpperCase(), 'bzm-' + c);
  add('TWO', 'bzm-two'); add('ALL', 'bzm-all'); add('SEED', 'bzm-seed'); add('STMT', 'bzm-stmt'); add('PROOF', 'bzm-proof');
  add('ANSWER', 'bzm-answer');
  for (const s of STATES) add('S_' + s, 'bzm-' + s);
}
const STATES = ['unaffected', 'low', 'half', 'high', 'full', 'broken', 'obstruction', 'unknown'];
const STATEWORDS = { unaffected: 'not affected', low: 'slightly weaker', half: 'weaker', high: 'much weaker', full: 'at its limit',
  broken: 'fails', obstruction: 'a known obstruction', unknown: 'not known' };
const LIGHT = 256;                              // added to the number of a colour: the same colour, lighter
let mode = 'library', levelPick = '';
let OV = null, OVC = null, OVWORDS = null;      // what a change touches: a class for every node, the colour and the words of each class
let ANSWERS = null;                             // the declarations that answer the chosen question
let CONDITIONAL, GROUPC, LBIT, ROWSOF;
const step = (v, cuts) => { let i = 0; while (i < cuts.length && v >= cuts[i]) i++; return i; };

function setUp() {
  CONDITIONAL = new Uint8Array(NF);
  SITE.rows.forEach((row) => { if (row.cond && row.fid != null) CONDITIONAL[row.fid] = 1; });
  const levels = SITE.levels.map((level) => level.level), libs = [P.PDE, P.SYM, P.FLOAT];
  let lib = 0;
  GROUPC = SITE.groups.map((g) => (g.kind === 'row' ? P['L' + levels.indexOf(g.level)] : g.kind === 'shared' ? P.SHARED : libs[lib++ % libs.length]));
  LBIT = SITE.rows.map((row) => 1 << levels.indexOf(row.level));
  ROWSOF = {};
  SITE.levels.forEach((level) => { ROWSOF[level.level] = level.rows; });
}
function levelsOf(mask) {                       // how many levels reach a declaration
  let bits = 0;
  for (let r = 0; mask; r++, mask >>>= 1) if (mask & 1) bits |= LBIT[r];
  let n = 0;
  for (; bits; bits &= bits - 1) n++;
  return n;
}
const SHARE = [0, 2, 4, 5, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8];     // the step of the ramp for 1, 2, 3, 4 to 5, 6 to 8, 9 or more levels
function levelClass(d) {                        // the colour of a declaration by the levels, or -1 for none
  const mask = MASK[d];
  if (!mask) return -1;
  if (!levelPick) return P.R0 + SHARE[levelsOf(mask)];
  const rows = ROWSOF[levelPick];
  let hit = -1, count = 0;
  for (let j = 0; j < rows.length; j++) if (mask >> rows[j] & 1) { hit = j; count++; }
  return count === 0 ? -1 : count === 1 ? P.A + hit % 6 : count === rows.length ? P.ALL : P.TWO;
}
const CUTS = { distance: [1, 2, 3, 5, 8, 13, 21], used: [1, 2, 4, 8, 16, 32, 128, 1024], cert: [1, 2, 10, 100], certsum: [1, 10, 100, 1000],
  secs: [0, 1, 5, 20, 60, 180, 600, 1800], secsum: [1, 60, 600, 3600, 36000, 360000] };
function declColour(d, f) {
  if (OV) return OV[d] ? OVC[OV[d]] : P.DIM;
  switch (mode) {
    case 'library': return FILEC[f] + (DKIND[d] === 116 ? 0 : LIGHT);
    case 'level': { const c = MASK ? levelClass(d) : -1; return c < 0 ? P.NONE : c; }
    case 'distance': return DDIST[d] < 0 ? P.NONE : P.R0 + 8 - step(DDIST[d], CUTS.distance);
    case 'used': return DUSED[d] ? P.R0 + step(DUSED[d], CUTS.used) : P.NONE;
    case 'theorems': return DKIND[d] === 116 ? P.R6 : P.R2;
    case 'certified': return DCERT[d] ? P.R0 + [0, 3, 5, 7, 8][step(DCERT[d], CUTS.cert)] : P.NONE;
    default: return FILEC[f];
  }
}
function dominant(classOf, partly) {            // the colour of every file and folder from the colours of its declarations
  const used = [], at = new Int16Array(512).fill(-1);
  const counts = [];                            // per colour: a running sum over the files
  const fileTop = new Int16Array(NFILE).fill(-1), fileHit = new Int32Array(NFILE);
  const tally = new Int32Array(512);
  for (let f = 0; f < NFILE; f++) {
    let best = -1, bestN = 0, hit = 0;
    const seen = [];
    for (let d = FD0[f]; d < FD0[f + 1]; d++) {
      const c = classOf(d);
      if (c < 0) continue;
      if (!tally[c]) seen.push(c);
      tally[c]++; hit++;
    }
    for (const c of seen) {
      if (tally[c] > bestN) { best = c; bestN = tally[c]; }
      if (at[c] < 0) { at[c] = used.length; used.push(c); counts.push(new Int32Array(NFILE + 1)); }
      counts[at[c]][f + 1] = tally[c];
      tally[c] = 0;
    }
    fileTop[f] = best; fileHit[f] = hit;
    FILEC[f] = best < 0 ? (partly ? P.DIM : P.NONE) : best + (partly && 2 * hit < FD0[f + 1] - FD0[f] ? LIGHT : 0);
  }
  for (const sums of counts) for (let f = 0; f < NFILE; f++) sums[f + 1] += sums[f];
  for (let i = 0; i < NF; i++) {
    const a = FO.f0[i], b = a + FO.fn[i];
    let best = -1, bestN = 0, hit = 0;
    for (let j = 0; j < used.length; j++) { const n = counts[j][b] - counts[j][a]; hit += n; if (n > bestN) { best = used[j]; bestN = n; } }
    FOLDC[i] = best < 0 ? (partly ? P.DIM : P.NONE) : best + (partly && 2 * hit < FD0[b] - FD0[a] ? LIGHT : 0);
  }
}
function recolour() {
  if (!S) return;
  if (!FOLDC) { FOLDC = new Int16Array(NF); FILEC = new Int16Array(NFILE); }
  if (OV && filesReady) { dominant((d) => (OV[d] ? OVC[OV[d]] : -1), true); legend(); requestDraw(); return; }
  if (mode === 'level' && MASK && filesReady) { dominant(levelClass, false); legend(); requestDraw(); return; }
  const blue = P.R0 + 5;
  for (let i = 0; i < NF; i++) {
    const n = FO.fn[i];
    let c = P.NONE;
    if (mode === 'library' || mode === 'level') c = FO.group[i] >= 0 ? GROUPC[FO.group[i]] : blue;
    else if (mode === 'distance') c = FO.dist[i] < 0 ? P.NONE : P.R0 + 8 - step(FO.dist[i], CUTS.distance);
    else if (mode === 'used') c = P.R0 + step(Math.exp(FO.used[i] / 100) - 1, CUTS.used);
    else if (mode === 'theorems') c = filesReady && FD0[FO.f0[i] + n] > FD0[FO.f0[i]] ? P.R0 + [1, 3, 5, 6, 8][step(FO.thm[i] / (FD0[FO.f0[i] + n] - FD0[FO.f0[i]]), [0.2, 0.4, 0.6, 0.8])] : P.NONE;
    else if (mode === 'certified') c = FO.cert[i] ? P.R0 + [0, 2, 4, 6, 8][step(FO.cert[i], CUTS.certsum)] : P.NONE;
    else if (mode === 'time') c = FO.timed[i] ? P.R0 + [1, 1, 3, 5, 6, 7, 8][step(FO.secs[i], CUTS.secsum)] : P.NONE;
    FOLDC[i] = c;
  }
  if (filesReady) for (let f = 0; f < NFILE; f++) {
    const n = FD0[f + 1] - FD0[f];
    let c = P.NONE;
    if (mode === 'library' || mode === 'level') c = FGROUP[f] >= 0 ? GROUPC[FGROUP[f]] : blue;
    else if (mode === 'distance') c = FDIST[f] < 0 ? P.NONE : P.R0 + 8 - step(FDIST[f], CUTS.distance);
    else if (mode === 'used') c = FUSED[f] ? P.R0 + step(FUSED[f], CUTS.used) : P.NONE;
    else if (mode === 'theorems') c = n ? P.R0 + [1, 3, 5, 6, 8][step(FTHM[f] / n, [0.2, 0.4, 0.6, 0.8])] : P.NONE;
    else if (mode === 'certified') c = FCERT[f] ? P.R0 + [0, 2, 4, 6, 8][step(FCERT[f], CUTS.certsum)] : P.NONE;
    else if (mode === 'time') c = FSECS[f] < 0 ? P.NONE : P.R0 + step(FSECS[f], CUTS.secs);
    FILEC[f] = c;
  }
  legend();
  requestDraw();
}

function legend() {
  const sw = (c, words, cls) => '<span class="bzm-sw"><i' + (cls ? ' class="' + cls + '"' : ' style="background:' + PAL[c] + '"') + '></i>' + esc(words) + '</span>';
  const ramp = (from, list, to) => '<span class="bzm-ramp">' + esc(from) + '<span>' + list.map((c) => '<i style="background:' + PAL[c] + '"></i>').join('') + '</span>' + esc(to) + '</span>';
  const blues = [1, 2, 3, 4, 5, 6, 7, 8].map((i) => P.R0 + i);
  let out = '';
  if (OV) out = OVWORDS.map((w, c) => (c && w && (!change || change.classes[c]) ? sw(OVC[c], w) : '')).join('') + sw(P.DIM, 'not touched') + (ANSWERS && change && change.steps ? sw(0, 'answers a question about it', 'ring') : '');
  else if (mode === 'library') out = (SITE.levels.length ? ramp('BlowupZoo, level ' + SITE.levels[0].level, SITE.levels.map((level, j) => P['L' + j]), 'level ' + SITE.levels[SITE.levels.length - 1].level) : '') + sw(P.SHARED, 'shared lemmas')
    + SITE.groups.filter((g) => g.kind === 'library').map((g, j) => sw([P.PDE, P.SYM, P.FLOAT][j % 3], g.label)).join('') + sw(P.EXT, 'Mathlib and Lean');
  else if (mode === 'level' && !levelPick) out = ramp('reached by the main theorems of 1 level', [2, 4, 5, 6, 7, 8].map((i) => P.R0 + i), '9 or more') + sw(P.NONE, 'of none');
  else if (mode === 'level') {
    const rows = ROWSOF[levelPick] || [];
    out = rows.map((r, j) => sw(P.A + j % 6, plain(SITE.rows[r].name) + (rows.length > 1 ? ' only' : ''))).join('')
      + (rows.length > 2 ? sw(P.TWO, 'several rows') : '') + (rows.length > 1 ? sw(P.ALL, 'all rows of the level') : '') + sw(P.NONE, 'not reached by this level');
  } else if (mode === 'distance') out = ramp('a main theorem', blues.slice().reverse(), '21 or more uses away') + sw(P.NONE, 'not reached');
  else if (mode === 'used') out = ramp('used by 1 (a file: imported by 1)', blues, '1,024 or more') + sw(P.NONE, 'by none');
  else if (mode === 'theorems') out = ramp('a file: few theorems', [1, 3, 5, 6, 8].map((i) => P.R0 + i), 'mostly theorems') + sw(P.R6, 'a theorem') + sw(P.R2, 'a definition');
  else if (mode === 'certified') out = ramp('1 certified computation', [2, 4, 6, 8].map((i) => P.R0 + i), '1,000 or more') + sw(P.NONE, 'none');
  else if (mode === 'time') out = ramp('a file: built in under 1 s', blues, '30 min or more') + sw(P.NONE, 'no recorded time');
  if (SITE.rows.some((row) => row.cond)) out += sw(0, 'conditional', 'dash');
  $('legend').innerHTML = out;
}
function setMode(next, level) {
  mode = next; levelPick = level || '';
  $('mode').value = mode; $('level').value = levelPick; $('level-pick').hidden = mode !== 'level';
  if (mode === 'level' && !MASK) loadMasks().then(() => whenFiles).then(recolour);
  recolour(); writeHash();
}

// ---------- choosing a node, and the address ----------
function select(node, how) {
  selected = node; LINKS = null;
  if (node && node.type === 'decl') needDecl(node.id).then(() => { if (selected === node) { showNode(); requestDraw(); if (how && how.fly) focus(node); } });
  if (node) { tab = 'node'; showPanel(); if (how && how.fly && (node.type !== 'decl' || DLOADED[node.id])) focus(node); } else if (tab === 'node') hidePanel();
  requestDraw(); writeHash();
}
function up() {
  if (!selected) { home(); return; }
  const parent = parentOf(selected);
  if (parent) select(parent, { fly: true }); else { select(null); home(); }
}
function keyOf(node) {
  if (!node) return '';
  if (node.type === 'folder') return 'F' + REPO[node.id] + ':' + FO.path[node.id];
  if (node.type === 'file') return 'M' + REPO[FPAR[node.id]] + ':' + filePath(node.id);
  if (node.type === 'decl') { const f = fileOf(node.id); return 'D' + REPO[FPAR[f]] + ':' + filePath(f) + ':' + (nameOf(node.id) || ''); }
  if (node.type === 'level') return 'L' + SITE.levels[node.id].level;
  return 'X';
}
function nodeOf(key) {                          // a promise of the node that a key of the address names
  const kind = key[0], rest = key.slice(1);
  if (kind === 'L') { const l = SITE.levels.findIndex((it) => it.level === rest); return Promise.resolve(l < 0 ? null : { type: 'level', id: l }); }
  if (kind === 'X') return Promise.resolve({ type: 'ext', id: 0 });
  const colon = rest.indexOf(':'), repo = Number(rest.slice(0, colon));
  let path = rest.slice(colon + 1), name = '';
  if (kind === 'F') { const i = folderAt(repo, path); return Promise.resolve(i < 0 ? null : { type: 'folder', id: i }); }
  if (kind === 'D') { const cut = path.indexOf('.lean:'); name = path.slice(cut + 6); path = path.slice(0, cut + 5); }
  return whenFiles.then(() => {
    const slash = path.lastIndexOf('/'), i = folderAt(repo, slash < 0 ? '' : path.slice(0, slash));
    const f = i < 0 ? -1 : fileIn(i, path.slice(slash + 1, -5));
    if (f < 0) return null;
    if (kind === 'M' || FD0[f + 1] === FD0[f]) return { type: 'file', id: f };
    return loadNames(tileOfDecl(FD0[f])).then((list) => {
      const base = DTILE[tileOfDecl(FD0[f])];
      for (let d = FD0[f]; d < FD0[f + 1]; d++) if (list[d - base] === name) return { type: 'decl', id: d };
      return { type: 'file', id: f };
    });
  });
}
let hashTimer = 0, lastHash = '';
function writeHash() {
  clearTimeout(hashTimer);
  hashTimer = setTimeout(() => {
    const parts = [];
    if (selected) parts.push('at=' + encodeURIComponent(keyOf(selected)));
    if (mode !== 'library') parts.push('c=' + mode + (levelPick ? ':' + levelPick : ''));
    if (change) parts.push('ch=' + encodeURIComponent(change.key));
    parts.push('v=' + view.x.toFixed(1) + ',' + view.y.toFixed(1) + ',' + view.k.toPrecision(4));
    lastHash = '#' + parts.join('&');
    try { history.replaceState(null, '', lastHash); } catch (e) { /* a page opened from a folder may refuse */ }
  }, 250);
}
function readHash(first) {
  let hash = location.hash.slice(1);
  try { hash = decodeURIComponent(hash); } catch (e) { /* an address that was cut: read it as it is */ }
  if (!hash || '#' + location.hash.slice(1) === lastHash) { if (first) home(true); return; }
  if (hash.startsWith('row-')) {
    const row = SITE.rows.find((r) => r.slug === hash.slice(4));
    home(true);
    if (row && row.fid != null) { setMode('level', row.level); select({ type: 'folder', id: row.fid }, { fly: true }); }
    return;
  }
  const named = /^(x|q|h|set|c|k)-(.+)$/.exec(hash);   // an id of the lists of what can be switched on
  if (named) { home(true); whenAsked(whenFiles, () => applyNamed(named[1], named[2])); return; }
  const args = {};
  for (const part of location.hash.slice(1).split('&')) {
    const eq = part.indexOf('=');
    if (eq > 0) try { args[part.slice(0, eq)] = decodeURIComponent(part.slice(eq + 1)); } catch (e) { /* a part that was cut is left out */ }
  }
  if (args.c) { const cut = args.c.indexOf(':'); setMode(cut < 0 ? args.c : args.c.slice(0, cut), cut < 0 ? '' : args.c.slice(cut + 1)); }
  const v = (args.v || '').split(',').map(Number);
  if (v.length === 3 && v.every(isFinite) && v[2] > 0) flyTo({ x: v[0], y: v[1], k: v[2] }, true); else home(true);
  if (args.at) nodeOf(args.at).then((node) => { if (node) select(node, { fly: v.length !== 3 }); });
  if (args.ch) whenAsked(whenFiles, () => applyKey(args.ch));
}
// ---------- the pointer, the wheel, the keys ----------
const pointers = new Map();
let moved = 0, pinch = null, tip = null;
function zoomAt(px, py, factor) {
  const k = clamp(view.k * factor, kmin(), KMAX);
  const wx = (px - W / 2) / view.k + view.x, wy = (py - H / 2) / view.k + view.y;
  view.k = k; view.x = wx - (px - W / 2) / k; view.y = wy - (py - H / 2) / k;
  flight = null; atHome = false; requestDraw(); writeHash();
}
function local(e) { const box = stage.getBoundingClientRect(); return [e.clientX - box.left, e.clientY - box.top]; }
stage.addEventListener('wheel', (e) => {
  e.preventDefault();
  const p = local(e);
  zoomAt(p[0], p[1], Math.exp(-e.deltaY * (e.deltaMode === 1 ? 0.05 : e.ctrlKey ? 0.01 : 0.0016)));
}, { passive: false });
stage.addEventListener('pointerdown', (e) => {
  if (e.target.closest('.bzm-pill')) return;
  pointers.set(e.pointerId, local(e));
  moved = 0; flight = null;
  if (pointers.size === 2) { const pts = [...pointers.values()]; pinch = Math.hypot(pts[0][0] - pts[1][0], pts[0][1] - pts[1][1]); }
  stage.classList.add('drag');
  hideTip();
});
window.addEventListener('pointermove', (e) => {
  const before = pointers.get(e.pointerId);
  if (!before) { if (e.target === cv) hover(e); else if (hovered) { hovered = null; hideTip(); requestDraw(); } return; }
  const p = local(e);
  if (pointers.size === 1) {
    moved += Math.abs(p[0] - before[0]) + Math.abs(p[1] - before[1]);
    view.x -= (p[0] - before[0]) / view.k; view.y -= (p[1] - before[1]) / view.k;
    atHome = false; requestDraw();
  } else if (pointers.size === 2) {
    pointers.set(e.pointerId, p);
    const pts = [...pointers.values()], far = Math.hypot(pts[0][0] - pts[1][0], pts[0][1] - pts[1][1]);
    if (pinch) zoomAt((pts[0][0] + pts[1][0]) / 2, (pts[0][1] + pts[1][1]) / 2, far / pinch);
    pinch = far; moved += 9;
  }
  pointers.set(e.pointerId, p);
});
const release = (e) => {
  if (!pointers.has(e.pointerId)) return;
  const p = pointers.get(e.pointerId);
  pointers.delete(e.pointerId);
  if (!pointers.size) stage.classList.remove('drag');
  pinch = null;
  if (e.type === 'pointerup' && moved < 5 && !pointers.size) {
    const node = pick(p[0], p[1]);
    if (node && selected && node.type === selected.type && node.id === selected.id) focus(node); else select(node, { fly: !!node && node.type !== 'decl' });
  } else writeHash();
};
window.addEventListener('pointerup', release);
window.addEventListener('pointercancel', release);
stage.addEventListener('dblclick', (e) => { const p = local(e); zoomAt(p[0], p[1], 2); });
function hover(e) {
  const p = local(e), node = pick(p[0], p[1]);
  const same = node && hovered && node.type === hovered.type && node.id === hovered.id;
  if (!same) { hovered = node; requestDraw(); }
  stage.style.cursor = node ? 'pointer' : '';
  if (!node) { hideTip(); return; }
  if (!tip) { tip = document.createElement('div'); tip.id = 'bzm-tip'; document.body.appendChild(tip); }
  if (!same) tip.innerHTML = esc(titleOf(node)) + '<small>' + esc(lineOf(node)) + '</small>';
  tip.hidden = false;
  tip.style.left = Math.min(e.clientX + 14, window.innerWidth - tip.offsetWidth - 8) + 'px';
  tip.style.top = Math.min(e.clientY + 16, window.innerHeight - tip.offsetHeight - 8) + 'px';
}
function hideTip() { if (tip) tip.hidden = true; }
stage.addEventListener('pointerleave', () => { hovered = null; hideTip(); requestDraw(); });
function lineOf(node) {                         // one line of words about a node, for the tip
  if (node.type === 'folder') { const i = node.id; return counted(FO.fn[i], 'file', 'files') + ', ' + counted(FO.lines[i], 'line', 'lines'); }
  if (node.type === 'file') { const f = node.id; return counted(FD0[f + 1] - FD0[f], 'declaration', 'declarations') + ', ' + counted(FLINES[f], 'line', 'lines'); }
  if (node.type === 'decl') { const d = node.id; return (KINDS[String.fromCharCode(DKIND[d])] || 'declaration') + ', ' + counted(DLN[d], 'line', 'lines'); }
  if (node.type === 'level') return plain(SITE.levels[node.id].title);
  return fmt(S.ext.constants) + ' constants outside the four repositories';
}
document.addEventListener('keydown', (e) => {
  const typing = /^(INPUT|SELECT|TEXTAREA)$/.test(e.target.tagName);
  if (e.key === 'Escape') { if (typing) { e.target.blur(); closeResults(); } else up(); return; }
  if (typing || e.ctrlKey || e.metaKey || e.altKey) return;
  if (e.key === '/') { e.preventDefault(); $('q').focus(); }
  else if (e.key === '+' || e.key === '=') zoomAt(W / 2, H / 2, 1.5);
  else if (e.key === '-') zoomAt(W / 2, H / 2, 1 / 1.5);
  else if (e.key === '0') home();
  else if (e.key.startsWith('Arrow')) {
    const d = 0.18 * Math.min(W, H) / view.k;
    if (e.key === 'ArrowLeft') view.x -= d; else if (e.key === 'ArrowRight') view.x += d; else if (e.key === 'ArrowUp') view.y -= d; else view.y += d;
    e.preventDefault(); requestDraw(); writeHash();
  }
});
$('crumbs').addEventListener('click', (e) => {
  const a = e.target.closest('a[data-type]');
  if (a) select({ type: a.dataset.type, id: Number(a.dataset.id) }, { fly: true });
});

// ---------- the panel ----------
const panel = $('panel');
let tab = 'node';                               // what the panel shows: what is chosen, or the choice of a change
function showPanel() {
  panel.hidden = false;
  panel.innerHTML = '<button class="x" type="button" data-act="close">Close</button>'
    + '<div class="tabs"><button type="button" data-act="tab-node" aria-pressed="' + (tab === 'node') + '">What is chosen</button>'
    + '<button type="button" data-act="tab-change" aria-pressed="' + (tab === 'change') + '">What a change affects</button></div><div id="pane"></div>';
  $('b-change').setAttribute('aria-pressed', tab === 'change' || change ? 'true' : 'false');
  if (tab === 'node') showNode(); else showChange();
  resizeSoon();
}
function hidePanel() { panel.hidden = true; $('b-change').setAttribute('aria-pressed', change ? 'true' : 'false'); resizeSoon(); }
function resizeSoon() { requestAnimationFrame(resize); }
const at = (node, words, cls) => '<a class="at' + (cls ? ' ' + cls : '') + '" data-type="' + node.type + '" data-id="' + node.id + '">' + words + '</a>';
const pairs = (list) => '<dl>' + list.filter(Boolean).map((p) => '<dt>' + p[0] + '</dt><dd>' + p[1] + '</dd>').join('') + '</dl>';
const within = (a, i) => a <= i && i < a + FO.size[a];           // is the folder i the folder a or inside it?
const duration = (s) => (s < 90 ? s.toFixed(s < 10 ? 1 : 0) + ' s' : s < 5400 ? Math.round(s / 60) + ' min' : (s / 3600).toFixed(1) + ' h');

function inline(s) {                            // set code and math aside before interpreting Markdown
  const spans = [];
  // mathematics stands between dollars, or as code after a dollar ($`...`, $$`...`), which is read before code alone
  return esc(s).replace(/(?<!\\)\$\$`([^`]+)`|(?<!\\)\$`([^`]+)`|`([^`]+)`|(?<!\\)\$\$([^$]+)\$\$|(?<!\\)\$([^$]+)\$/g, (m, shownCode, mathCode, code, shown, math) => {
    const display = shownCode ?? shown, tex = display ?? mathCode ?? math;
    const span = code != null ? '<code>' + code + '</code>'
      : '<span class="tex" data-latex="' + tex + '"' + (display != null ? ' data-display="true"' : '') + '>' + tex + '</span>';
    return '\u0001' + (spans.push(span) - 1) + '\u0001';
  })
    .replace(/\[([^\]]+)\]\(([^)\s]+)\)/g, (m, words, url) => (/^https?:\/\//.test(url) ? '<a href="' + url + '">' + words + '</a>' : words))
    .replace(/&lt;(https?:\/\/[^\s<>]+?)&gt;/g, '<a href="$1">$1</a>')              // an address between angle brackets
    .replace(/(^|[\s(])(https?:\/\/[^\s<]*[^\s<.,;:)])/g, '$1<a href="$2">$2</a>')
    .replace(/\*\*([^*]+)\*\*/g, '<b>$1</b>').replace(/(^|[\s(])\*([^*\s][^*]*)\*/g, '$1<i>$2</i>')
    .replace(/\u0001(\d+)\u0001/g, (m, j) => spans[j]);
}
// A docstring as HTML. Read line by line: code between fences, and a block that is set in by four spaces, stay as
// they are written; a line that begins with # is a heading; lines between bars are the rows of a table; a line that
// begins with a mark of a list is an item, with its number when it has one, and the lines set in under it belong to
// it; a line that is set in and is a formula and nothing else, and every line of a block that is set in as a whole,
// is a formula on a line of its own; the other lines are paragraphs.
const FORMULA = /^(?:(?:`[^`]+`[\s,.;:]*)+|\$\$?`[^`]+`[\s,.;:]*|\$\$[^$]+\$\$[\s,.;:]*|\$[^$]+\$[\s,.;:]*)$/;       // code spans alone, or one span of mathematics, and then at most marks of punctuation
function cells(row) {                           // the cells of a row of a table; a bar inside code parts no cells
  const out = [];
  let cell = '', code = false;
  for (const ch of row.trim().slice(1, -1)) {
    if (ch === '`') code = !code;
    if (ch === '|' && !code) { out.push(cell.trim()); cell = ''; } else cell += ch;
  }
  out.push(cell.trim());
  return out;
}
function md(text) {
  const lines = text.replace(/\r/g, '').split('\n'), item = /^\s*([-*]|\d+[.)])\s+/, fence = /^\s*```/, head = /^#+\s/;
  let out = '', i = 0;
  while (i < lines.length) {
    if (!lines[i].trim()) { i++; continue; }
    if (fence.test(lines[i])) {
      const body = [];
      for (i++; i < lines.length && !fence.test(lines[i]); i++) body.push(lines[i]);
      i++;
      out += '<pre>' + esc(body.join('\n')) + '</pre>';
      continue;
    }
    if (head.test(lines[i])) { out += '<h3>' + inline(lines[i].replace(/^#+\s*/, '')) + '</h3>'; i++; continue; }
    const block = [];                           // the lines up to an empty line, a fence or a heading
    for (; i < lines.length && lines[i].trim() && !fence.test(lines[i]) && !head.test(lines[i]); i++) block.push(lines[i]);
    const setIn = !item.test(block[0]) && block.every((l) => /^\s{2,}/.test(l));
    if (block.length > 1 && block.every((l) => /^\s*\|.*\|\s*$/.test(l))) {         // a table; the row of dashes under its head is left out
      const rows = block.filter((l) => !/^[\s|:-]+$/.test(l)).map(cells);
      out += '<table class="bzm-lv">' + rows.map((row, j) => '<tr>' + row.map((c) => (j ? '<td>' : '<th>') + inline(c) + (j ? '</td>' : '</th>')).join('') + '</tr>').join('') + '</table>';
      continue;
    }
    if (setIn && block.every((l) => /^\s{4,}/.test(l))) { out += '<pre>' + esc(block.join('\n')) + '</pre>'; continue; }
    let para = [], shown = [], items = null, ordered = false, numbered = false;        // numbered: the line before was an item with a number
    const open = (text) => (text.match(/`/g) || []).length % 2 === 1;        // a code span is still open at the end of the text
    const flush = () => {
      if (para.length) out += '<p>' + inline(para.join(' ')) + '</p>';
      if (shown.length) out += '<p class="display">' + shown.map(inline).join('<br>') + '</p>';
      if (items) out += (ordered ? '<ol>' : '<ul>') + items.map((it) => '<li' + (ordered && it.n != null ? ' value="' + it.n + '"' : '') + '>' + inline(it.text) + '</li>').join('') + (ordered ? '</ol>' : '</ul>');
      para = []; shown = []; items = null;
    };
    block.forEach((l, j) => {
      const t = l.trim(), deep = /^\s{2,}/.test(l), number = /^\s*(\d+)[.)]\s/.exec(l);
      // A line with the mark of an item is an item, unless it is a line of a sentence that happens to begin so: a code
      // span of the lines before it is still open, or it is a number in a paragraph that does not end with a stop or
      // a colon and that no line with the next number follows, or it is a number other than 1 on a line that is set
      // in under a bullet and follows no numbered item.
      let marked = item.test(l);
      if (marked && items) marked = !open(items[items.length - 1].text) && !(number && !ordered && deep && Number(number[1]) !== 1 && !numbered);
      else if (marked && para.length) {
        marked = !open(para.join(' ')) && (!number || /[.:;]$/.test(para[para.length - 1])
          || block.slice(j + 1).some((later) => new RegExp('^\\s*' + (Number(number[1]) + 1) + '[.)]\\s').test(later)));
      }
      numbered = marked && !!number;
      if (marked) {
        if (!items) { flush(); items = []; ordered = !!number; }
        items.push({ n: number ? Number(number[1]) : null, text: l.replace(item, '') });
      } else if (items && (deep || item.test(l))) items[items.length - 1].text += ' ' + t;
      else if (deep && (setIn || FORMULA.test(t))) {                    // a formula on a line of its own
        if (para.length || items) flush();
        if (shown.length && open(shown[shown.length - 1])) shown[shown.length - 1] += ' ' + t;        // a code span that goes on from the line before
        else shown.push(t);
      } else {
        if (items || shown.length) flush();
        para.push(t);
      }
    });
    flush();
  }
  return out;
}
const TOKEN = /(\/-[\s\S]*?-\/|--[^\n]*)|("(?:[^"\\\n]|\\.)*")|\b(theorem|lemma|def|abbrev|structure|class|instance|inductive|where|by|fun|let|have|show|from|with|match|if|then|else|namespace|open|section|end|variable|noncomputable|private|protected|opaque|axiom|example|at|using|calc|do|in|deriving|extends|mutual|termination_by|decreasing_by|macro|attribute|public|meta|obtain|intro|exact|refine|rw|simp|simpa|constructor|rcases|cases|apply|unfold|ext)\b/g;
function hl(text) {
  let out = '', last = 0;
  text.replace(TOKEN, (m, c, s, k, where) => { out += esc(text.slice(last, where)) + '<span class="' + (c ? 'hc' : s ? 'hs' : 'hk') + '">' + esc(m) + '</span>'; last = where + m.length; return m; });
  return out + esc(text.slice(last));
}
const OPENS = '([{\u27e8\u2983', CLOSES = ')]}\u27e9\u2984';     // the last two pairs: the angle brackets and the strict implicit brackets
function skipped(s, i) {                        // where a comment or a string that begins at i ends, or i
  const n = s.length, ch = s[i];
  if (ch === '-' && s[i + 1] === '-') { const e = s.indexOf('\n', i); return e < 0 ? n : e; }
  if (ch === '/' && s[i + 1] === '-') {
    let depth = 1, j = i + 2;
    while (depth && j < n) { if (s[j] === '/' && s[j + 1] === '-') { depth++; j += 2; } else if (s[j] === '-' && s[j + 1] === '/') { depth--; j += 2; } else j++; }
    return j;
  }
  if (ch === '"') { let j = i + 1; while (j < n && s[j] !== '"') j += s[j] === '\\' ? 2 : 1; return j + 1; }
  return i;
}
function wordAt(s, i, w) {                      // is the word w at i, and no part of a longer name?
  return s.startsWith(w, i) && !/[\w.']/.test(s[i - 1] || ' ') && !/[\w']/.test(s[i + w.length] || ' ');
}
// Does the line at i open an alternative `| pattern => value`, and no absolute value? An alternative has its `=>`
// before the next `:=`. Lines without `=>` up to the next line that begins with a bar, whose bars pair up, with no
// space after the first, are an absolute value, also when alternatives follow: the statement of a theorem by cases
// may end with such lines.
function alternative(s, i) {
  let depth = 0, bars = 0, spaced = false, first = true;
  for (; i < s.length; i++) {
    const j = skipped(s, i);
    if (j !== i) { i = j - 1; continue; }
    const ch = s[i];
    if (OPENS.indexOf(ch) >= 0) depth++;
    else if (CLOSES.indexOf(ch) >= 0) depth--;
    else if (depth > 0) continue;
    else if (ch === '=' && s[i + 1] === '>') return true;
    else if (ch === ':' && s[i + 1] === '=') return false;
    else if (ch === '|' && first) { if (!bars) spaced = /\s/.test(s[i + 1] || ' '); bars++; }
    else if (ch === '\n' && first && /^\s*\|/.test(s.slice(i + 1, i + 40))) { if (!spaced && bars % 2 === 0) return false; first = false; }
  }
  return false;
}
// The docstring of a declaration and its statement: the source up to the proof or the body. The statement ends at
// the `:=` that opens the proof or the body, at the first alternative of a definition by cases, at the first
// constructor of an inductive type, or after `where`. A `:=` inside brackets, in a comment or a string, or of a `let`,
// a `have`, a `letI` or a `haveI` of the statement does not end it, and neither does a line that begins with the
// bar of an absolute value.
function parts(text, kind) {
  let doc = '', rest = text.replace(/^\s+/, '');
  if (rest.startsWith('/--')) {
    let depth = 1, i = 3;
    while (depth && i < rest.length) {
      const o = rest.indexOf('/-', i), c = rest.indexOf('-/', i);
      if (c < 0) { i = rest.length; break; }
      if (o >= 0 && o < c) { depth++; i = o + 2; } else { depth--; i = c + 2; }
    }
    doc = rest.slice(3, i - 2).trim(); rest = rest.slice(i).replace(/^\s+/, '');
  }
  let depth = 0, end = -1, pending = 0, matching = false;
  for (let i = 0; i < rest.length && end < 0; i++) {
    const j = skipped(rest, i);
    if (j !== i) { i = j - 1; continue; }
    const ch = rest[i];
    if (ch === "'" && rest[i + 2] === "'" && (OPENS + CLOSES).indexOf(rest[i + 1]) >= 0) { i += 2; continue; }     // a bracket as a character
    if (OPENS.indexOf(ch) >= 0) depth++;
    else if (CLOSES.indexOf(ch) >= 0) depth--;
    else if (depth > 0) continue;
    else if (ch === ':' && rest[i + 1] === '=') { if (pending) { pending--; i++; } else end = i; }
    else if ((ch === 'l' && (wordAt(rest, i, 'let') || wordAt(rest, i, 'letI'))) || (ch === 'h' && (wordAt(rest, i, 'have') || wordAt(rest, i, 'haveI')))) pending++;
    else if (ch === 'm' && wordAt(rest, i, 'match')) matching = true;
    else if (ch === 'w' && wordAt(rest, i, 'where') && i > 0 && /\s/.test(rest[i - 1])) end = i + 5;
    else if (ch === '\n' && !matching && /^\s*\|/.test(rest.slice(i + 1, i + 40)) && (kind === 'inductive type' || alternative(rest, i + 1))) end = i;
  }
  const stmt = (end < 0 ? rest.split('\n').slice(0, 14).join('\n') : rest.slice(0, end)).trim();
  return { doc: doc, stmt: stmt };
}
function sectionsOf(folder, file) {             // the steps of the proofs in words that name the folder of a node, or its file
  const out = [];
  SITE.sections.forEach((proof, p) => {
    let best = null, depth = -1;
    proof.steps.forEach((s) => {
      if (file >= 0 && s.files.includes(file)) { best = s; depth = 1e9; }
      for (const a of s.folders) if (within(a, folder) && DEPTH[a] > depth) { best = s; depth = DEPTH[a]; }
    });
    if (best) out.push({ proof: proof, step: best });
  });
  return out;
}
function sectionWords(list) {
  if (!list.length) return '';
  return '<h2>In the proofs in words</h2><ul class="pick">' + list.map((it) => '<li><a href="' + UP + esc(it.step.url) + '">'
    + (it.step.number === 'A' ? 'Background' : 'Step ' + esc(it.step.number)) + ': ' + esc(it.step.title) + '</a>'
    + (it.step.page ? ' &middot; <a href="' + UP + esc(it.proof.pdf) + '#page=' + it.step.page + '">page ' + it.step.page + '</a>' : '') + ' <small>' + esc(it.proof.title) + '</small></li>').join('') + '</ul>';
}
const mainTheorems = (row) => (row.ids.length ? '<br><small>' + (row.ids.length === 1 ? 'main theorem' : 'main theorems') + '</small> '
  + row.ids.map((d, j) => at({ type: 'decl', id: d }, esc(row.theorems[j]), 'mono')).join(', ') : '');
// The files whose declarations the declarations of a file use, and the files whose declarations use them: each a map
// of a file to the number of such uses.
function fileLinks(f) {
  const uses = new Map(), users = new Map();
  for (let d = FD0[f]; d < FD0[f + 1]; d++) {
    for (const u of usesOf(d).keys()) { const g = fileOf(u); if (g !== f) uses.set(g, (uses.get(g) || 0) + 1); }
    for (const u of usersOf(d).keys()) { const g = fileOf(u); if (g !== f) users.set(g, (users.get(g) || 0) + 1); }
  }
  return { uses: uses, users: users };
}
const LINKED = 400;                             // up to so many lines are drawn to what uses the chosen circle
function rowLine(r, extra) {
  const row = SITE.rows[r];
  return '<li><a href="' + UP + esc(row.url) + '">Level ' + esc(row.level) + '</a>: ' + row.name + (row.cond ? ' <small>' + esc(row.cond) + '</small>' : '') + (extra || '') + '</li>';
}
function levelWords(mask) {
  const rows = [];
  for (let r = 0; r < SITE.rows.length; r++) if (mask >> r & 1) rows.push(r);
  if (!rows.length) return '<h2>Levels of the ladder</h2><p class="s">No main theorem of the ladder reaches it.</p>';
  return '<h2>Levels whose main theorems reach it</h2><ul class="pick">' + rows.map((r) => rowLine(r)).join('') + '</ul>';
}
function declList(found, limit, flagged) {      // a list of declarations with their files; `found` maps a declaration to 3 or 1
  const all = [...found.keys()].sort((a, b) => (found.get(b) - found.get(a)) || a - b), shown = all.slice(0, limit);
  const item = (d) => '<li>' + at({ type: 'decl', id: d }, esc(nameOf(d) || 'declaration ' + d), 'mono')
    + (flagged ? ' <small>' + (found.get(d) === 3 ? flagged[0] : flagged[1]) + '</small>' : '') + '</li>';
  return { html: '<ul class="pick">' + shown.map(item).join('') + '</ul>' + (all.length > limit ? '<button class="more" type="button" data-act="more">Show all ' + fmt(all.length) + '</button>' : ''),
    need: Promise.all([...new Set(shown.map(tileOfDecl))].map(loadNames)) };
}

function showNode() {
  const pane = $('pane');
  if (!pane || tab !== 'node') return;
  const node = selected;
  if (!node) { pane.innerHTML = '<p class="note">Click a circle of the map, or search, to see what it is. Choose &ldquo;What a change affects&rdquo; to see what depends on a thought experiment, a question, a hypothesis, a constant or a declaration.</p>'; return; }
  const still = () => selected === node && tab === 'node' && $('pane') === pane;
  if (node.type === 'folder') showFolder(pane, node.id, still);
  else if (node.type === 'file') showFile(pane, node.id, still);
  else if (node.type === 'decl') showDecl(pane, node.id, still);
  else if (node.type === 'level') showLevel(pane, node.id);
  else showExt(pane, still);
  panel.scrollTop = 0;
}

function showFolder(pane, i, still) {
  const repo = S.repos[REPO[i]], a = FO.f0[i], b = a + FO.fn[i], decls = filesReady ? FD0[b] - FD0[a] : null;
  const rows = SITE.rows.map((row, r) => (row.fid === i ? r : -1)).filter((r) => r >= 0);
  let out = '<div class="k">' + (FO.parent[i] === 0 ? 'Repository' : 'Folder &middot; ' + esc(repo.name)) + '</div><h2 class="name">' + esc(FO.parent[i] === 0 ? repo.name : FO.path[i] + '/') + '</h2><div id="readme"></div>';
  out += pairs([['Files', fmt(FO.fn[i])], decls != null && ['Declarations', fmt(decls) + (decls ? ', of them ' + counted(FO.thm[i], 'theorem', 'theorems') : '')], ['Lines', fmt(FO.lines[i])],
    FO.cert[i] ? ['Certified computations', fmt(FO.cert[i])] : null,
    FO.timed[i] ? ['Recorded build time', duration(FO.secs[i]) + (FO.timed[i] < FO.fn[i] ? ' for ' + fmt(FO.timed[i]) + ' of its files' : '')] : null,
    FO.dist[i] >= 0 ? ['Nearest main theorem', FO.dist[i] === 0 ? 'holds one' : counted(FO.dist[i], 'use away', 'uses away')] : ['Nearest main theorem', 'no main theorem reaches it']]);
  if (rows.length) {
    out += '<h2>On the ladder</h2><ul class="pick">' + rows.map((r) => {
      const row = SITE.rows[r];
      return rowLine(r, (row.n != null ? ' <small>its main theorems reach ' + counted(row.n, 'declaration', 'declarations') + '</small>' : '')
        + (row.proof ? ' &middot; <a href="' + UP + esc(row.proof[1]) + '">proof graph</a>' : '') + (row.assumed ? ' &middot; <a href="' + UP + esc(row.assumed[1]) + '">' + esc(row.assumed[2] || 'what it assumes') + '</a>' : '') + mainTheorems(row));
    }).join('') + '</ul><p><button class="go" type="button" data-act="level" data-level="' + esc(SITE.rows[rows[0]].level) + '">Colour by what this level reaches</button></p><div id="shares"></div>';
  }
  if (REPO[i] >= 0) out += '<p><a href="' + esc(FO.parent[i] === 0 ? SITE.links[REPO[i]].replace(/\/blob\/.*$/, '') : treeLink(REPO[i], FO.path[i])) + '">Open it on GitHub</a></p>';
  const kids = KIDS[i].map((k) => ({ node: { type: 'folder', id: k }, lines: FO.lines[k], words: FO.name[k] + '/' }));
  if (filesReady) for (let f = a; f < a + FO.own[i]; f++) kids.push({ node: { type: 'file', id: f }, lines: FLINES[f], words: FNAME[f] + '.lean' });
  kids.sort((p, q) => q.lines - p.lines);
  if (kids.length) out += '<h2>What it holds</h2><ul class="pick">' + kids.slice(0, 40).map((kid) => '<li>' + at(kid.node, esc(kid.words), 'mono') + ' <small>' + counted(kid.lines, 'line', 'lines') + '</small></li>').join('')
    + '</ul>' + (kids.length > 40 ? '<p class="note">and ' + counted(kids.length - 40, 'smaller one', 'smaller ones') + '</p>' : '');
  out += sectionWords(sectionsOf(i, -1));
  pane.innerHTML = out;
  // the first paragraph of its README; a folder that is one circle with the folder that it alone holds has those of both
  if (S.readme.includes(i)) loadReadme().then((t) => { if (still() && t[i]) $('readme').innerHTML = t[i].split('\n\n').map((words) => '<p>' + inline(words) + '</p>').join(''); });
  if (rows.length) $('shares').innerHTML = sharesOf(SITE.rows[rows[0]].level);
}

function sharesOf(level) {                      // the declarations by the rows of a level whose main theorems reach them, as a table
  const list = ROWSOF[level], count = new Map();
  if (!MASK || list.length < 2) return '';
  for (let d = 0; d < ND; d++) { let key = 0; for (let j = 0; j < list.length; j++) if (MASK[d] >> list[j] & 1) key |= 1 << j; if (key) count.set(key, (count.get(key) || 0) + 1); }
  const lines = [...count.entries()].sort((p, q) => q[1] - p[1]).map((e) => '<tr><td>' + list.filter((r, j) => e[0] >> j & 1).map((r) => plain(SITE.rows[r].name)).join(' and ')
    + (e[0] === (1 << list.length) - 1 ? ' (all rows)' : list.filter((r, j) => e[0] >> j & 1).length === 1 ? ' only' : '') + '</td><td class="n">' + fmt(e[1]) + '</td></tr>').join('');
  return '<table class="bzm-lv"><thead><tr><th>Reached by the main theorems of</th><th>Declarations</th></tr></thead><tbody>' + lines + '</tbody></table>';
}
function showLevel(pane, l) {
  const level = SITE.levels[l];
  pane.innerHTML = '<div class="k">Level of the ladder</div><h2 class="name">Level ' + esc(level.level) + '. ' + level.title + '</h2><ul class="pick">' + level.rows.map((r) => {
    const row = SITE.rows[r];
    return rowLine(r, (row.n != null ? ' <small>its main theorems reach ' + counted(row.n, 'declaration', 'declarations') + '</small>' : ' <small>not measured</small>')
      + (row.fid != null ? ' &middot; ' + at({ type: 'folder', id: row.fid }, 'its folder') : '') + (row.proof ? ' &middot; <a href="' + UP + esc(row.proof[1]) + '">proof graph</a>' : '')
      + (row.assumed ? ' &middot; <a href="' + UP + esc(row.assumed[1]) + '">' + esc(row.assumed[2] || 'what it assumes') + '</a>' : '') + mainTheorems(row));
  }).join('') + '</ul>' + (level.rows.length > 1 ? '<h2>What the rows share</h2>' + (sharesOf(level.level) || '<p class="note">Loading</p>') : '')
    + '<p><a href="' + UP + esc(level.url) + '">Open the level</a></p><p class="note">The map is coloured by what the main theorems of this level reach. Choose another colouring above to leave it.</p>';
}

function showFile(pane, f, still) {
  const i = FPAR[f], repo = REPO[i], n = FD0[f + 1] - FD0[f], path = filePath(f);
  let mask = 0;
  if (MASK) for (let d = FD0[f]; d < FD0[f + 1]; d++) mask |= MASK[d];
  let out = '<div class="k">File &middot; ' + esc(S.repos[repo].name) + '</div><h2 class="name mono">' + esc(path) + '</h2>';
  out += pairs([['Module', '<span class="mono">' + esc(moduleOf(f)) + '</span>'], ['Lines', fmt(FLINES[f])], ['Declarations', fmt(n) + (n ? ', of them ' + counted(FTHM[f], 'theorem', 'theorems') : '')],
    ['Imports', counted(FIMP[f], 'module', 'modules')], ['Imported by', counted(FUSED[f], 'module', 'modules')], FSECS[f] >= 0 ? ['Recorded build time', duration(FSECS[f])] : null,
    FCERT[f] ? ['Certified computations', fmt(FCERT[f])] : null,
    ['Nearest main theorem', FDIST[f] < 0 ? 'no main theorem reaches it' : FDIST[f] === 0 ? 'holds one' : counted(FDIST[f], 'use away', 'uses away')]]);
  out += '<p><a href="' + esc(sourceLink(repo, path)) + '">Open it on GitHub</a></p>';
  if (FDOC[f]) out += '<h2>Module docstring</h2><div class="doc" id="doc"><p class="note">Loading</p></div>';
  if (MASK) out += levelWords(mask);
  out += sectionWords(sectionsOf(i, f));
  if (n) out += '<h2>Declarations</h2><div id="decls"><p class="note">Loading</p></div>'
    + '<h2>Files that its declarations use</h2><div id="fuses"><p class="note">Loading the uses</p></div><h2>Files whose declarations use it</h2><div id="fusers"></div>';
  pane.innerHTML = out;
  if (FDOC[f]) docOf(f).then((text) => { if (still()) $('doc').innerHTML = md(text) + (FDOC[f] === 2 ? '<p class="note">The first ' + fmt(S.doc) + ' characters of the module docstring; the rest is on GitHub.</p>' : ''); });
  if (n) loadGraph().then(() => {                 // the files that it uses and that use it, with a line on the map to each
    if (!still()) return;
    const got = fileLinks(f);
    LINKS = { type: 'file', id: f, uses: [...got.uses.keys()], users: got.users.size <= LINKED ? [...got.users.keys()] : [] };
    requestDraw();
    const list = (found) => {
      const all = [...found.entries()].sort((p, q) => q[1] - p[1] || p[0] - q[0]);
      return !all.length ? '<p class="note">None.</p>' : '<ul class="pick">' + all.slice(0, 15).map((e) => '<li>' + at({ type: 'file', id: e[0] }, esc(filePath(e[0])), 'mono')
        + ' <small>' + counted(e[1], 'use', 'uses') + '</small></li>').join('') + '</ul>' + (all.length > 15 ? '<p class="note">and ' + counted(all.length - 15, 'more file', 'more files') + '</p>' : '');
    };
    $('fuses').innerHTML = list(got.uses);
    $('fusers').innerHTML = list(got.users) + '<p class="note">On the map a line leads to each file that it uses'
      + (got.users.size > LINKED ? '.' : got.users.size ? ', and a dashed line to each file that uses it.' : '.') + '</p>';
  });
  if (n) loadNames(tileOfDecl(FD0[f])).then((list) => {
    if (!still()) return;
    const base = DTILE[tileOfDecl(FD0[f])], items = [];
    for (let d = FD0[f]; d < FD0[f + 1]; d++) items.push('<li>' + at({ type: 'decl', id: d }, esc(list[d - base]), 'mono') + '</li>');
    $('decls').innerHTML = '<ul class="pick">' + items.join('') + '</ul>';
  });
}

function showDecl(pane, d, still) {
  if (!DLOADED[d] || !nameOf(d)) { pane.innerHTML = '<p class="note">Loading</p>'; return; }
  const f = fileOf(d), i = FPAR[f], repo = REPO[i], path = filePath(f), name = nameOf(d), kind = KINDS[String.fromCharCode(DKIND[d])] || 'declaration';
  const last = DL0[d] + DLN[d] - 1;
  let out = '<div class="k">' + esc(kind[0].toUpperCase() + kind.slice(1)) + ' &middot; ' + esc(S.repos[repo].name) + '</div><h2 class="name mono">' + esc(name) + '</h2>';
  const tags = (TAGGED.get(d) || []).map((t) => '<span class="badge tag" data-act="question" data-q="' + t[0] + '" title="Show the theorems that answer this question">answers: '
    + esc(SITE.toggles.questions[t[0]].title) + ' (' + esc(SITE.toggles.scopes[t[1]]) + ')</span>').join('');
  const webs = (CONSTOF.get(d) || []).map((t) => '<span class="badge tag" data-act="const" data-i="' + t[0] + '" title="Show what depends on the declarations of the web that involve it">'
    + esc(roleWords(t[1])[0]) + ' ' + esc(TC[t[0]].id) + '</span>').join('');
  if (tags || webs) out += '<p>' + tags + webs + '</p>';
  out += '<div id="text"><p class="note">Loading the source</p></div>';
  out += pairs([['File', at({ type: 'file', id: f }, esc(path), 'mono') + ', <a href="' + esc(sourceLink(repo, path, DL0[d], last)) + '">lines ' + DL0[d] + (last > DL0[d] ? ' to ' + last : '') + ' on GitHub</a>'],
    ['Uses', counted(DUSES[d], 'declaration', 'declarations') + ' of the map' + (DEXT[d] ? ', ' + counted(DEXT[d], 'constant', 'constants') + ' of Mathlib and Lean' : '')], ['Used by', counted(DUSED[d], 'declaration', 'declarations')],
    ['From a main theorem', DDIST[d] < 0 ? 'not reached' : DDIST[d] === 0 ? 'it is one' : counted(DDIST[d], 'use away', 'uses away')],
    DCERT[d] ? ['Certified computations', fmt(DCERT[d])] : null]);
  out += '<p><button class="go" type="button" data-act="depends">What depends on it</button><button class="go" type="button" data-act="rests">What it rests on</button></p>';
  if (MASK) out += levelWords(MASK[d]);
  out += sectionWords(sectionsOf(i, f));
  if (kind === 'structure' || kind === 'class') out += '<h2>Fields</h2><div id="fields"><p class="note">Loading</p></div>';
  out += '<h2>Uses</h2><div id="uses"><p class="note">Loading the uses</p></div><h2>Used by</h2><div id="users"></div><p class="note" id="lines"></p><h2>Lean source</h2><div id="source"></div>';
  pane.innerHTML = out;
  textOf(d).then((text) => {
    if (!still()) return;
    const p = parts(text, kind);
    $('text').innerHTML = (p.stmt ? '<pre class="stmt">' + hl(p.stmt) + '</pre>' : '') + (p.doc ? '<div class="doc">' + md(p.doc) + '</div>' : '');
    const lines = text.split('\n').length;
    $('source').innerHTML = '<pre class="src">' + hl(text) + '</pre>' + (lines < DLN[d] ? '<p class="note">The first ' + fmt(S.cap) + ' characters of ' + fmt(DLN[d]) + ' lines; the rest is on GitHub.</p>' : '');
  }, () => { if (still()) $('text').innerHTML = '<p class="note">The source did not load.</p>'; });
  if (kind === 'structure' || kind === 'class') loadStructures().then((table) => {
    if (!still()) return;
    const s = table.get(d);
    $('fields').innerHTML = !s ? '<p class="note">No field is recorded.</p>' : '<ul class="pick">' + s.f.map((fl, j) => '<li><a class="at mono" data-act="field" data-s="' + d + '" data-f="' + j + '">'
      + esc(fl[0]) + '</a> <small>read by ' + fmt(declsOf(fl[2])) + '</small></li>').join('') + '</ul><p class="note">Choose a field to see what depends on it. '
      + (declsOf(s.w) ? counted(declsOf(s.w), 'declaration takes', 'declarations take') + ' the structure apart and may read every field. ' : '') + (declsOf(s.b) ? counted(declsOf(s.b), 'builds', 'build') + ' it.' : '') + '</p>';
  });
  loadGraph().then(() => {
    if (!still()) return;
    const fill = (id, found, flagged, limit) => {
      const list = declList(found, limit, flagged);
      list.need.then(() => { if (still()) { const again = declList(found, limit, flagged); $(id).innerHTML = found.size ? again.html : '<p class="note">None.</p>'; const more = $(id).querySelector('[data-act="more"]'); if (more) more.onclick = () => fill(id, found, flagged, 1e9); } });
    };
    const uses = usesOf(d), users = usersOf(d);
    LINKS = { type: 'decl', id: d, uses: [...uses.keys()], users: users.size <= LINKED ? [...users.keys()] : [] };
    requestDraw();
    fill('uses', uses, ['in its statement' + (kind === 'theorem' ? '' : ' or definition'), 'in its proof'], 24);
    fill('users', users, ['in its statement or definition', 'in its proof'], 24);
    $('lines').textContent = 'On the map a line leads to each declaration that it uses' + (users.size > LINKED ? '.' : users.size ? ', and a dashed line to each that uses it.' : '.');
  });
}

function showExt(pane, still) {
  pane.innerHTML = '<div class="k">Outside the four repositories</div><h2 class="name">Mathlib, Lean and the other packages</h2><p>One circle without parts: the measurement records the names of the constants outside the four repositories and nothing else of them. Its area is one line for each constant that is loaded.</p>'
    + pairs([['Constants loaded', fmt(S.ext.constants)], S.ext.used ? ['Used directly by a declaration of the map', fmt(S.ext.used)] : null]) + '<div id="ext"></div>';
  loadExt().then((t) => {
    if (!still()) return;
    $('ext').innerHTML = '<h2>Used by the most declarations</h2><ul class="pick">' + t.top.slice(0, 30).map((it) => '<li><span class="mono">' + esc(it[0]) + '</span> <small>' + fmt(it[1]) + '</small></li>').join('')
      + '</ul><h2>Constants used, by first name</h2><ul class="pick">' + t.spaces.slice(0, 30).map((it) => '<li><span class="mono">' + esc(it[0]) + '</span> <small>' + fmt(it[1]) + '</small></li>').join('') + '</ul>';
  });
}

panel.addEventListener('click', (e) => {
  const link = e.target.closest('a.at[data-type]');
  if (link) { select({ type: link.dataset.type, id: Number(link.dataset.id) }, { fly: true }); return; }
  const el = e.target.closest('[data-act]');
  if (!el) return;
  const act = el.dataset.act;
  if (act === 'close') { tab = 'node'; hidePanel(); }
  else if (act === 'tab-node') { tab = 'node'; showPanel(); }
  else if (act === 'tab-change') { tab = 'change'; showPanel(); }
  else if (act === 'level') setMode('level', el.dataset.level);
  else if (act === 'depends' && selected && selected.type === 'decl') applyChange({ kind: 'decl', d: selected.id, back: true });
  else if (act === 'rests' && selected && selected.type === 'decl') applyChange({ kind: 'decl', d: selected.id, back: false });
  else if (act === 'field') applyChange({ kind: 'field', s: Number(el.dataset.s), f: Number(el.dataset.f) });
  else if (act === 'question') applyChange({ kind: 'question', q: Number(el.dataset.q) });
  else changeClick(el, act);
});
panel.addEventListener('toggle', (e) => {       // a class of a change is opened: its declarations, by name
  const el = e.target;
  if (!el.matches || !el.matches('details[data-class]') || !el.open || el.dataset.filled || !change) return;
  const list = change.lists[Number(el.dataset.class)], c = change;
  if (!list) return;
  Promise.all([...new Set(list.map(tileOfDecl))].map(loadNames)).then(() => {
    el.dataset.filled = '1';
    if (change === c) el.lastElementChild.innerHTML = '<ul class="pick">' + list.map((d) => '<li>' + at({ type: 'decl', id: d }, esc(nameOf(d)), 'mono') + '</li>').join('') + '</ul>';
  }, () => { el.lastElementChild.innerHTML = '<p class="note">The names did not load. Close it and open it again.</p>'; });
}, true);

// ---------- what a change affects ----------
let change = null;                              // what is switched on: its key for the address, its words, its counts
let MARKS = null, QUIET = 0;                    // the files that it touches, when the declarations that it touches are few; the class that counts as not touched
const MARKED = 300, LISTED = 300;               // a change that touches up to so many declarations has rings, and up to so many declarations of a class are listed by name
const declsOf = (nodes) => nodes.reduce((n, v) => n + (v < ND ? 1 : 0), 0);     // how many of some nodes are declarations: a generated constant is none
function placeOf(f) {                           // where a file stands: its repository and the first two names of its path
  const p = filePath(f).split('/');
  return REPO[FPAR[f]] + ':' + p.slice(0, Math.min(2, p.length - 1)).join('/');
}
const TAGGED = new Map();                       // a declaration -> the questions that it answers, with the word of its scope
const T = SITE.toggles;
T.questions.forEach((q, qi) => q.answers.forEach((a) => { if (!TAGGED.has(a[0])) TAGGED.set(a[0], []); TAGGED.get(a[0]).push([qi, a[1]]); }));
// The constants and the conditions of the web of constants (constants.py, `toggles`). Each is switched on like a choice,
// with the declarations of the web that involve it, each in a role of T.roles.
const TC = T.constants || [];
const CONSTOF = new Map();                      // a declaration -> the constants and conditions that it involves, with its role
TC.forEach((c, ci) => c.ds.forEach((p) => { if (!CONSTOF.has(p[0])) CONSTOF.set(p[0], []); CONSTOF.get(p[0]).push([ci, p[1]]); }));
const ROLEWORDS = { meaning: ['the meaning of', 'declaration of its meaning', 'declarations of its meaning'],
  value: ['a value of', 'theorem of a value', 'theorems of its values'], derivation: ['a bound of', 'derivation that bounds it', 'derivations that bound it'],
  input: ['a relation that takes', 'relation that takes it as an input', 'relations that take it as an input'], closes: ['closes', 'theorem that closes it', 'theorems that close it'] };
const roleWords = (r) => ROLEWORDS[(T.roles || [])[r]] || ['involves', 'declaration that involves it', 'declarations that involve it'];
const STATUSWORDS = { proved: 'proved in Lean', printed: 'printed in a paper', estimated: 'estimated', derived: 'derived, not certified' };

function closure(seeds, back, meaning) {        // the nodes that reach the seeds (back) or that the seeds reach, through all edges or through meaning edges
  const seen = new Uint8Array(NN), stack = [];
  for (const v of seeds) if (!seen[v]) { seen[v] = 1; stack.push(v); }
  while (stack.length) {
    const v = stack.pop();
    if (back) {
      for (let e = ROFF[v]; e < ROFF[v + 1]; e++) { const u = RSRC[e]; if (!seen[u] && (!meaning || RFLAG[e])) { seen[u] = 1; stack.push(u); } }
    } else {
      const end = meaning ? GOFF[v] + GM[v] : GOFF[v + 1];
      for (let e = GOFF[v]; e < end; e++) { const u = GTGT[e]; if (!seen[u]) { seen[u] = 1; stack.push(u); } }
    }
  }
  return seen;
}
function stepsOfFiles(proof) {                  // of every file: the step of a proof in words that holds it, or -1
  const ofFolder = new Int16Array(NF).fill(-1), out = new Int16Array(NFILE).fill(-1);
  proof.steps.forEach((s, at) => s.folders.forEach((i) => { ofFolder[i] = at; }));
  for (let i = 1; i < NF; i++) if (ofFolder[i] < 0) ofFolder[i] = ofFolder[FO.parent[i]];
  for (let f = 0; f < NFILE; f++) out[f] = ofFolder[FPAR[f]];
  proof.steps.forEach((s, at) => s.files.forEach((f) => { out[f] = at; }));
  return out;
}
function answersOf(questions) {
  const out = new Set();
  for (const q of questions) for (const a of q.answers) out.add(a[0]);
  return out;
}

let wanted = 0;                                 // the number of the change that was asked for last: one that comes later than a newer one is dropped
// A change that the address names is asked for when the address is read, and found when the parts of the map that it
// needs have come. It is dropped when another change was asked for meanwhile, or the changes were turned off.
function whenAsked(parts, find) {
  const mine = ++wanted;
  return parts.then((got) => (mine === wanted ? find(got) : null));
}
function applyChange(spec) {
  const mine = ++wanted;
  status('Finding what it touches');
  return Promise.all([whenFiles, loadMasks()]).then(() => {
    if (spec.kind === 'decl' || spec.kind === 'set' || spec.kind === 'const') {
      const item = spec.kind === 'const' ? TC[spec.i] : null, set = spec.kind === 'set' ? T.choices[spec.i] : null;
      const seeds = set ? set.ds : item ? item.ds.map((p) => p[0]) : [spec.d];
      if (set || item) spec.back = true;
      return Promise.all([loadGraph()].concat(seeds.map(needDecl))).then(() => {
        const all = closure(seeds, spec.back, false), mean = closure(seeds, spec.back, true);
        const ov = new Uint8Array(NN);
        for (let v = 0; v < NN; v++) ov[v] = mean[v] ? 2 : all[v] ? 1 : 0;
        for (const d of seeds) ov[d] = 3;
        const name = set || item ? '' : nameOf(spec.d);
        const phrases = [null, ['declaration whose proof rests on it', 'declarations whose proof rests on it'], ['declaration whose statement or definition depends on it', 'declarations whose statement or definition depends on it'],
          ['declaration is chosen', 'declarations are chosen']];
        if (item) return constantChange(item, spec.i, ov, phrases);
        if (set) return { ov: ov, colours: [0, P.PROOF, P.STMT, P.SEED], back: true, words: ['', 'its proof rests on it', 'its statement or definition depends on it', 'what is chosen'], phrases: phrases,
          title: plain(set.title), key: 'set:' + set.id, set: spec.i, at: { type: 'decl', id: seeds[0] },
          note: plain(set.words) + ' In Lean: ' + set.names.join(', ') + '. The others are the declarations that reach these through uses in the kernel graph.' };
        return { ov: ov, colours: [0, P.PROOF, P.STMT, P.SEED], back: spec.back,
          phrases: spec.back ? phrases : [null, ['declaration that a proof below it uses', 'declarations that a proof below it uses'], ['declaration that its statement uses, itself or through definitions', 'declarations that its statement uses, itself or through definitions'], phrases[3]],
          words: spec.back ? ['', 'its proof rests on it', 'its statement or definition depends on it', 'the chosen declaration']
            : ['', 'used in a proof below it', 'used in its statement, or in a definition that the statement uses', 'the chosen declaration'],
          title: (spec.back ? 'What depends on ' : 'What rests under ') + name, key: (spec.back ? 'dep:' : 'rest:') + keyOf({ type: 'decl', id: spec.d }),
          note: spec.back ? 'Every declaration that reaches it through uses in the kernel graph. Where the chain runs through statements and definitions only, the statement changes with it; otherwise only a proof rests on it.'
            : 'Every declaration that it reaches through uses in the kernel graph: what its statement is made of, and what its proof rests on.' };
      });
    }
    if (spec.kind === 'field') {
      return Promise.all([loadGraph(), loadStructures(), needDecl(spec.s)]).then(() => {
        const s = STRUCT.get(spec.s), field = s.f[spec.f], seeds = field[2].concat(s.w);
        const all = closure(seeds, true, false), mean = closure(seeds, true, true), ov = new Uint8Array(NN);
        for (let v = 0; v < NN; v++) ov[v] = mean[v] ? 2 : all[v] ? 1 : 0;
        for (const v of s.b) ov[v] = 5;           // who builds the structure proves the field, whatever else of it it uses
        for (const v of s.w) ov[v] = 4;
        for (const v of field[2]) ov[v] = 3;
        // how many build the structure and how many take it apart, each with how many of them stand in another class
        const shared = (nodes, own, one, many) => { const also = declsOf(nodes.filter((v) => ov[v] !== own));
          return fmt(declsOf(nodes)) + (also ? '; ' + fmt(also) + ' of them also ' + (also === 1 ? one : many) + ' counted there' : ''); };
        // A field of a conditional level is a hypothesis: the panel then says which conditional theorems of the level rest on a reader.
        const level = T.hypotheses.find((h) => h.families.some((fam) => fam.fields.some((fl) => fl[1] === spec.s && fl[2] === spec.f)));
        return { ov: ov, colours: [0, P.PROOF, P.STMT, P.SEED, P.TWO, P.C], back: true,
          phrases: [null, ['declaration whose proof rests on a reader', 'declarations whose proof rests on a reader'], ['declaration whose statement or definition depends on a reader', 'declarations whose statement or definition depends on a reader'],
            ['declaration reads the field', 'declarations read the field'], ['declaration takes the structure apart', 'declarations take the structure apart'],
            ['declaration builds the structure, so it proves the field', 'declarations build the structure, so they prove the field']],
          words: ['', 'its proof rests on a reader', 'its statement or definition depends on a reader', 'reads the field', 'takes the structure apart', 'builds the structure'],
          title: (level ? 'The ' + (level.one || 'hypothesis') + ' ' : 'The field ') + s.name.slice(s.name.lastIndexOf('.') + 1) + '.' + field[0], key: 'fld:' + field[0] + '@' + keyOf({ type: 'decl', id: spec.s }), at: { type: 'decl', id: spec.s },
          level: level || null, depends: level ? level.theorems.map((t) => all[t[0]] === 1) : null,
          note: (seeds.length ? 'A field is read where a constant uses its projection or has a kernel projection of it (' + counted(declsOf(field[2]), 'declaration', 'declarations') + '). A declaration that takes the structure apart may read every field ('
            + shared(s.w, 4, 'reads the field and is', 'read the field and are') + '). What depends on these is touched with them.' : 'No declaration reads this field and none takes the structure apart: in the kernel graph nothing depends on it.')
            + ' A declaration that builds the structure proves the field ('
            + shared(s.b, 5, 'reads the field or takes the structure apart and is', 'read the field or take the structure apart and are') + ').' };
      });
    }
    if (spec.kind === 'question') {
      const q = T.questions[spec.q], ov = new Uint8Array(NN), answers = answersOf([q]);
      for (const d of answers) ov[d] = 1;
      return { ov: ov, colours: [0, P.ANSWER], words: ['', 'answers the question'], phrases: [null, ['theorem answers the question', 'theorems answer the question']], answers: answers, title: q.title, key: 'q:' + q.id, question: spec.q, url: q.url,
        note: (q.text ? plain(q.text) + ' ' : '') + counted(answers.size, 'theorem carries', 'theorems carry') + ' the tag of this question in the Lean sources.' };
    }
    const x = T.experiments[spec.x], setting = x.settings[spec.s], proof = SITE.sections.find((p) => p.name === x.proof);
    const stepOf = stepsOfFiles(proof), ov = new Uint8Array(NN), bit = proof.row, cls = {}, counts = new Int32Array(proof.steps.length);
    STATES.forEach((s, j) => { cls[s] = j + 1; });
    for (let f = 0; f < NFILE; f++) {
      const at = stepOf[f], state = at < 0 ? null : setting.steps[at];
      for (let d = FD0[f]; d < FD0[f + 1]; d++) if (MASK[d] >> bit & 1) { if (at >= 0) counts[at]++; if (state) ov[d] = cls[state]; }
    }
    for (const pair of setting.named) ov[pair[0]] = cls[pair[1]];
    const asking = T.questions.filter((q) => q.experiments.includes(x.id));
    // `quiet` is the class of the steps that the experiment leaves as they are: they are drawn, and they count as not touched.
    return { ov: ov, colours: [0].concat(STATES.map((s) => (s === 'unaffected' ? P.R0 + 2 : P['S_' + s]))), words: [''].concat(STATES.map((s) => STATEWORDS[s])),
      quiet: cls.unaffected, only: proof.row, whole: setting.whole,
      answers: answersOf(asking), title: x.title + ': ' + plain(setting.label), key: 'x:' + x.id + ':' + spec.s, experiment: spec, steps: { proof: proof, setting: setting, counts: counts }, url: x.url,
      note: plain(x.question) + ' The declarations of each step of the proof in words stand in the colour of what the experiment does to the step.' };
  }).then((found) => {
    if (mine !== wanted) return;                // another change was asked for meanwhile, or this one was turned off
    OV = found.ov; OVC = found.colours; OVWORDS = found.words; ANSWERS = found.answers || null;
    const classes = new Int32Array(OVC.length), rows = SITE.rows.map(() => 0), quiet = found.quiet || 0, files = [], places = new Map();
    for (let f = 0; f < NFILE; f++) {
      let hit = 0;
      for (let d = FD0[f]; d < FD0[f + 1]; d++) {
        if (!OV[d]) continue;
        classes[OV[d]]++;
        if (OV[d] === quiet) continue;
        hit++;
        for (let r = 0, m = MASK[d]; m; r++, m >>>= 1) if (m & 1) rows[r]++;
      }
      if (!hit) continue;
      files.push(f);
      const key = placeOf(f);
      places.set(key, (places.get(key) || 0) + hit);
    }
    const lists = [];                           // of each class that has few declarations: which they are
    for (let j = 1; j < classes.length; j++) lists[j] = found.question == null && j !== quiet && classes[j] && classes[j] <= LISTED ? [] : null;
    for (let d = 0; d < ND; d++) if (OV[d] && lists[OV[d]]) lists[OV[d]].push(d);
    found.classes = classes; found.rows = rows; found.places = places; found.lists = lists;
    found.hit = SITE.rows.map((row) => row.ids.some((d) => OV[d] > 0 && OV[d] !== quiet));
    // rings only for a change that touches few declarations; a larger one shows by its colour
    const touched = classes.reduce((n, count, j) => n + (j === quiet ? 0 : count), 0);
    QUIET = quiet; MARKS = found.question == null && touched <= MARKED ? files : null;
    change = found;
    recolour(); status(); tab = 'change'; showPanel(); writeHash(); frame();
  }, (error) => { if (mine === wanted) status('It could not be found: a part of the map did not load'); console.error(error); });
}
// A constant or a condition of the web of constants, switched on: what depends on the declarations of the web that
// involve it (1 through a proof, 2 through a statement or a definition), and these declarations (3).
function constantChange(item, i, ov, phrases) {
  const count = new Map();
  for (const p of item.ds) count.set(p[1], (count.get(p[1]) || 0) + 1);
  const parts = [...count.keys()].sort((a, b) => a - b).map((r) => { const w = roleWords(r); return counted(count.get(r), w[1], w[2]); });
  return { ov: ov, colours: [0, P.PROOF, P.STMT, P.SEED], back: true,
    words: ['', 'its proof rests on it', 'its statement or definition depends on it', 'a declaration of the web that involves it'],
    phrases: [null, phrases[1], phrases[2], ['declaration of the web involves it', 'declarations of the web involve it']],
    title: (item.kind === 'constant' ? 'The constant ' : 'The condition ') + item.id, key: (item.kind === 'constant' ? 'c:' : 'k:') + item.id,
    constant: i, url: item.url, link: 'Its row on the page of the constants', lead: item.title,
    note: item.title + '. ' + (item.ds.length ? 'The declarations of the web that involve it: ' + parts.join(', ') + '. The others are the declarations that reach these through uses in the kernel graph.'
      : 'No declaration of Lean involves it: its values and its relations are printed, not theorems, so nothing on the map depends on it.') };
}
function constantNamed(kind, name) {            // a constant (c) or a condition (k) by its id, switched on; null when there is none
  const i = TC.findIndex((it) => it.kind === (kind === 'c' ? 'constant' : 'condition') && it.id === name);
  return i < 0 ? null : applyChange({ kind: 'const', i: i });
}
function sig6(x) {                              // a number with six significant digits, as the page of the constants writes it
  if (x === 0) return '0';
  const r = Number(Math.abs(x).toPrecision(6)), e = r.toExponential(), cut = e.indexOf('e'), size = Number(e.slice(cut + 1)), minus = x < 0 ? '&minus;' : '';
  return size >= -4 && size < 6 ? minus + r : minus + e.slice(0, cut) + ' &times; 10<sup>' + (size < 0 ? '&minus;' + -size : size) + '</sup>';
}
function constantWords(item) {                  // its value and the status of that value, what it comes from and what it feeds
  const link = (id) => { const j = TC.findIndex((it) => it.id === id); return j < 0 ? '<code>' + esc(id) + '</code>' : '<a class="at mono" data-act="const" data-i="' + j + '">' + esc(id) + '</a>'; };
  const status = item.status ? ', ' + esc(STATUSWORDS[item.status] || item.status) + (item.status === 'proved' && item.assuming ? (item.said ? ', ' + esc(item.said) : ', assuming ' + esc(item.assuming)) : '') : '';
  let out = '<p class="s">' + (item.kind === 'constant' ? 'Its best value: ' : 'Its margin: ')
    + (item.value == null ? 'none' : sig6(item.value) + status) + '.</p>';
  if (item.come.length) out += '<p class="s">' + (item.kind === 'constant' ? 'It is derived from ' : 'It reads ') + item.come.map(link).join(', ') + '.</p>';
  if (item.feed.length) out += '<p class="s">It feeds ' + item.feed.map(link).join(', ') + '.</p>';
  return out;
}
function frame() {                              // bring what is touched into view
  let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
  const grow = (f) => { x0 = Math.min(x0, FX[f] - FR[f]); x1 = Math.max(x1, FX[f] + FR[f]); y0 = Math.min(y0, FY[f] - FR[f]); y1 = Math.max(y1, FY[f] + FR[f]); };
  for (let f = 0; f < NFILE; f++) for (let d = FD0[f]; d < FD0[f + 1]; d++) if (OV[d]) { grow(f); break; }
  if (x1 < x0) return;
  flyTo(fitOf((x0 + x1) / 2, (y0 + y1) / 2, Math.max(x1 - x0, 40), Math.max(y1 - y0, 40), 1.25));
}
function clearChange() {
  wanted++; status();                           // a change that is still being found is dropped, and the line that says so goes
  change = null; OV = null; OVC = null; OVWORDS = null; ANSWERS = null; MARKS = null; QUIET = 0;
  recolour(); writeHash();
  if (!panel.hidden) showPanel();
  $('b-change').setAttribute('aria-pressed', tab === 'change' && !panel.hidden ? 'true' : 'false');
}
function applyKey(key) {                        // a change, from its key in the address: a promise of it, or null when the key names nothing
  const cut = key.indexOf(':'), kind = key.slice(0, cut), rest = key.slice(cut + 1);
  if (kind === 'q') { const q = T.questions.findIndex((it) => it.id === rest); return q < 0 ? null : applyChange({ kind: 'question', q: q }); }
  if (kind === 'x') { const p = rest.split(':'), x = T.experiments.findIndex((it) => it.id === p[0]); return x >= 0 && T.experiments[x].settings[Number(p[1])] ? applyChange({ kind: 'exp', x: x, s: Number(p[1]) }) : null; }
  if (kind === 'set') { const i = T.choices.findIndex((it) => it.id === rest); return i >= 0 && T.choices[i].ds.length ? applyChange({ kind: 'set', i: i }) : null; }
  if (kind === 'c' || kind === 'k') return constantNamed(kind, rest);
  if (kind === 'dep' || kind === 'rest') return whenAsked(nodeOf(rest), (node) => (node && node.type === 'decl' ? applyChange({ kind: 'decl', d: node.id, back: kind === 'dep' }) : null));
  if (kind !== 'fld') return null;
  const at = rest.indexOf('@');                 // a field, then the declaration of its structure
  return whenAsked(Promise.all([loadStructures(), nodeOf(rest.slice(at + 1))]), (got) => {
    const s = got[1] && got[1].type === 'decl' ? got[0].get(got[1].id) : null, f = s ? s.f.findIndex((it) => it[0] === rest.slice(0, at)) : -1;
    return f < 0 ? null : applyChange({ kind: 'field', s: s.d, f: f });
  });
}
// What an id of the lists of the page names, switched on (map.py, `anchor`): a thought experiment (x), with the first
// of its cases that changes a step or a declaration of the proof, or else the first that changes the theorem; a
// question (q); a hypothesis by the Lean name of its field (h); a choice (set); a constant (c) or a condition (k) of the web
// of constants.
function applyNamed(kind, name) {
  if (kind === 'x') {
    const x = T.experiments.findIndex((it) => it.id === name);
    if (x < 0) return null;
    const cases = T.experiments[x].settings;
    let s = cases.findIndex((it) => Object.keys(it.steps).some((k) => it.steps[k] !== 'unaffected') || it.named.some((p) => p[1] !== 'unaffected'));
    if (s < 0) s = Math.max(0, cases.findIndex((it) => it.whole && it.whole !== 'unaffected'));
    return applyChange({ kind: 'exp', x: x, s: s });
  }
  if (kind === 'q') { const q = T.questions.findIndex((it) => it.id === name); return q < 0 ? null : applyChange({ kind: 'question', q: q }); }
  if (kind === 'set') { const i = T.choices.findIndex((it) => it.id === name); return i >= 0 && T.choices[i].ds.length ? applyChange({ kind: 'set', i: i }) : null; }
  if (kind === 'c' || kind === 'k') return constantNamed(kind, name);
  for (const h of T.hypotheses) for (const fam of h.families) for (const fl of fam.fields) if (fl[5] === name) return applyChange({ kind: 'field', s: fl[1], f: fl[2] });
  return null;
}

function changeWords() {                        // what is on: its words, its counts, and the rows of the ladder that it touches
  const c = change;
  let out = '<div class="on-note"><p><b>' + esc(c.title) + '</b></p><p class="s">' + (c.lead != null && c.note.startsWith(c.lead) ? rich(c.lead) + esc(c.note.slice(c.lead.length)) : esc(c.note)) + (c.url ? ' <a href="' + UP + esc(c.url) + '">' + (c.link || 'Its page') + '</a>' : '') + '</p><ul class="pick">';
  for (let j = 1; j < c.classes.length; j++) {
    if (!c.classes[j]) continue;
    const phrase = c.phrases && c.phrases[j], one = c.classes[j] === 1;
    const line = '<span class="state" style="background:' + PAL[c.colours[j] & 255] + '"></span>'
      + esc(phrase ? fmt(c.classes[j]) + ' ' + (one ? phrase[0] : phrase[1]) : fmt(c.classes[j]) + (one ? ' declaration: ' : ' declarations: ') + c.words[j]);
    // a class with few declarations opens into their names, which are read when it is opened
    out += c.lists[j] ? '<li><details data-class="' + j + '"><summary>' + line + '</summary><div><p class="note">Loading the names</p></div></details></li>' : '<li>' + line + '</li>';
  }
  out += '</ul>';
  if (c.constant != null) out += constantWords(TC[c.constant]);
  if (c.level) out += '<table class="bzm-lv"><thead><tr><th>' + esc(c.level.theorem || 'Conditional theorem') + ' of level ' + esc(c.level.level) + '</th><th>Rests on a reader of the field</th></tr></thead><tbody>' + c.level.theorems.map((t, j) => '<tr'
    + (c.depends[j] ? ' class="hit"' : '') + '><td>' + at({ type: 'decl', id: t[0] }, esc(t[1]), 'mono') + (MAINROW.has(t[0]) ? '<br><small>a main theorem of the ladder</small>' : '') + '</td><td>' + (c.depends[j] ? 'yes' : 'no') + '</td></tr>').join('')
    + '</tbody></table>';
  if (c.steps) {
    const mark = (state) => '<span class="state" style="background:' + PAL[c.colours[STATES.indexOf(state) + 1] & 255] + '"></span>' + esc(STATEWORDS[state]);
    if (c.whole) out += '<p class="s">The theorem as a whole: ' + mark(c.whole) + '.</p>';
    out += '<table class="bzm-lv"><thead><tr><th>Step of the proof in words</th><th>Declarations</th><th>What it does to the step</th></tr></thead><tbody>' + c.steps.proof.steps.map((s, at) => {
      const state = c.steps.setting.steps[at];
      return '<tr><td><a href="' + UP + esc(s.url) + '">' + (s.number === 'A' ? 'Background' : esc(s.number) + '. ' + esc(s.title)) + '</a></td><td class="n">' + fmt(c.steps.counts[at]) + '</td><td>'
        + (state ? mark(state) : '') + '</td></tr>';
    }).join('') + '</tbody></table>';
  }
  const where = (places, head, unit) => {         // where declarations stand, by folder, two names deep: the twelve folders with the most
    const all = [...places.entries()].sort((p, q) => q[1] - p[1]);
    return !all.length ? '' : '<table class="bzm-lv"><thead><tr><th>' + head + '</th><th>' + unit + '</th></tr></thead><tbody>' + all.slice(0, 12).map((e) => {
      const cut = e[0].indexOf(':'), i = folderAt(Number(e[0].slice(0, cut)), e[0].slice(cut + 1));
      return '<tr><td>' + (i >= 0 ? at({ type: 'folder', id: i }, esc(e[0].slice(cut + 1)) + '/', 'mono') : esc(e[0].slice(cut + 1) || S.repos[Number(e[0].slice(0, cut))].name)) + '</td><td class="n">' + fmt(e[1]) + '</td></tr>';
    }).join('') + (all.length > 12 ? '<tr><td>' + counted(all.length - 12, 'more folder', 'more folders') + '</td><td class="n">' + fmt(all.slice(12).reduce((n, e) => n + e[1], 0)) + '</td></tr>' : '') + '</tbody></table>';
  };
  if (c.question != null) {
    const places = new Map();
    for (const d of c.answers) { const key = placeOf(fileOf(d)); places.set(key, (places.get(key) || 0) + 1); }
    out += where(places, 'Where its theorems stand', 'Theorems');
  }
  // The rows of the ladder that it touches. A thought experiment is about one proof: only the row of that proof is counted.
  const one = c.only != null;
  const lines = c.question != null ? '' : SITE.rows.map((row, r) => ((one ? r === c.only && c.rows[r] : c.rows[r] || c.hit[r]) ? '<tr' + (c.hit[r] && !one ? ' class="hit"' : '') + '><td>'
    + (row.fid != null ? at({ type: 'folder', id: row.fid }, 'Level ' + esc(row.level)) : 'Level ' + esc(row.level))
    + ' ' + row.name + '</td><td class="n">' + fmt(c.rows[r]) + '</td><td class="n">' + (row.n ? (100 * c.rows[r] / row.n).toFixed(c.rows[r] * 10 < row.n ? 1 : 0) + '%' : '') + '</td>' + (one ? '' : '<td>' + (c.hit[r] ? 'yes' : 'no') + '</td>') + '</tr>' : '')).join('');
  out += lines ? '<table class="bzm-lv"><thead><tr><th>Row of the ladder</th><th>' + (one ? 'Declarations in steps that it changes' : 'Declarations touched') + '</th><th>Share of what the row reaches</th>'
    + (one ? '' : '<th>A main theorem is touched</th>') + '</tr></thead><tbody>' + lines + '</tbody></table>'
    : c.question != null ? '' : one ? '<p class="s">It changes no step of the proof.</p>' : '<p class="s">No main theorem of the ladder reaches a declaration that it touches.</p>';
  if (c.question == null) out += where(c.places, one ? 'Where the steps that it changes stand' : 'Where what it touches stands', 'Declarations');
  if (c.answers && c.answers.size) {
    const list = [...c.answers].slice(0, 400);
    out += '<details><summary>The theorems that answer ' + (c.steps ? 'the questions about it' : 'it') + ' <small>' + fmt(c.answers.size) + '</small></summary><div id="answers"><p class="note">Loading the names</p></div></details>';
    Promise.all([...new Set(list.map(tileOfDecl))].map(loadNames)).then(() => {
      const el = $('answers');
      if (el && change === c) el.innerHTML = '<ul class="pick">' + list.map((d) => '<li>' + at({ type: 'decl', id: d }, esc(nameOf(d)), 'mono') + ' <small>' + (TAGGED.get(d) || []).map((t) => esc(T.scopes[t[1]])).filter((w, j, all) => all.indexOf(w) === j).join(', ') + '</small></li>').join('') + '</ul>';
    });
  }
  return out + '<p><button class="go on" type="button" data-act="off">Turn it off</button><button class="go" type="button" data-act="frame">Show all of it</button></p></div>';
}
function showChange() {
  const pane = $('pane');
  if (!pane) return;
  let out = change ? changeWords() : '<p class="s">Choose what changes. The map then shows in colour what depends on it, and this panel counts it in each row of the ladder. Turning it off restores the map.</p>';
  const groups = [];
  T.questions.forEach((q, qi) => { let g = groups.find((it) => it.name === q.group); if (!g) groups.push(g = { name: q.group, items: [] }); g.items.push(qi); });
  out += '<details' + (change && change.experiment ? ' open' : '') + '><summary>Thought experiments <small>' + T.experiments.length + ', on the proof of the forced Navier&ndash;Stokes blowup</small></summary>'
    + T.experiments.map((x, xi) => '<details' + (change && change.experiment && change.experiment.x === xi ? ' open' : '') + '><summary>' + esc(x.title) + '</summary><p class="s">' + x.question + ' <a href="' + UP + esc(x.url) + '">The answer</a></p><p>'
      + x.settings.map((s, si) => '<button class="go' + (change && change.experiment && change.experiment.x === xi && change.experiment.s === si ? ' on' : '') + '" type="button" data-act="exp" data-x="' + xi + '" data-s="' + si + '">' + s.label + '</button>').join('') + '</p></details>').join('') + '</details>';
  out += '<details' + (change && change.question != null ? ' open' : '') + '><summary>Questions, and the theorems that answer them <small>' + T.questions.length + '</small></summary>' + groups.map((g) => '<p class="k">' + esc(g.name) + '</p><ul class="pick">'
    + g.items.map((qi) => '<li><a class="at" data-act="question" data-q="' + qi + '">' + esc(T.questions[qi].title) + '</a> <small>' + counted(T.questions[qi].answers.length, 'theorem', 'theorems') + '</small></li>').join('') + '</ul>').join('') + '</details>';
  out += '<details><summary>Hypotheses and conditions <small>' + T.hypotheses.reduce((n, h) => n + h.families.reduce((m, fam) => m + fam.fields.length, 0), 0) + ' fields</small></summary>'
    + T.hypotheses.map((h) => '<details><summary>Level ' + esc(h.level) + ' <small>' + esc(h.title) + '</small></summary><p class="s"><a href="' + UP + esc(h.url) + '">' + esc(h.label || 'The list of what the level assumes') + '</a></p>'
      + h.families.map((fam) => '<details><summary>' + fam.title + ' <small>' + fam.fields.length + '</small></summary><ul class="pick">' + fam.fields.map((fl) => '<li><a class="at mono" data-act="field" data-s="' + fl[1] + '" data-f="' + fl[2] + '">'
        + esc(fl[0]) + '</a> <small>' + esc(fl[3]) + (fl[4] ? '; ' + esc(fl[4]) : '') + '</small></li>').join('') + '</ul></details>').join('') + '</details>').join('') + '</details>';
  const sets = [];
  T.choices.forEach((c, ci) => { let g = sets.find((it) => it.name === c.group); if (!g) sets.push(g = { name: c.group, items: [] }); g.items.push(ci); });
  out += sets.map((g) => '<details' + (change && change.set != null ? ' open' : '') + '><summary>' + esc(g.name) + ' <small>' + g.items.length + '</small></summary><ul class="pick">'
    + g.items.map((ci) => '<li><a class="at" data-act="set" data-i="' + ci + '">' + T.choices[ci].title + '</a><br><small>' + T.choices[ci].words + '</small></li>').join('') + '</ul></details>').join('');
  const families = [];
  TC.forEach((c, ci) => { let g = families.find((it) => it.name === c.group); if (!g) families.push(g = { name: c.group, items: [] }); g.items.push(ci); });
  if (TC.length) out += '<details' + (change && change.constant != null ? ' open' : '') + '><summary>Constants and conditions <small>' + TC.length + ', of the web of constants</small></summary>'
    + families.map((g) => '<p class="k">' + esc(g.name) + '</p><ul class="pick">' + g.items.map((ci) => '<li><a class="at mono' + (change && change.constant === ci ? ' on' : '') + '" data-act="const" data-i="' + ci + '">'
      + esc(TC[ci].id) + '</a> <small>' + rich(TC[ci].title) + '</small></li>').join('') + '</ul>').join('') + '</details>';
  out += '<details><summary>Any declaration</summary><p class="s">Choose a declaration on the map or with the search. Its panel has the buttons &ldquo;What depends on it&rdquo; and &ldquo;What it rests on&rdquo;, and for a structure the list of its fields.</p></details>';
  pane.innerHTML = out;
}
function changeClick(el, act) {
  if (act === 'exp') applyChange({ kind: 'exp', x: Number(el.dataset.x), s: Number(el.dataset.s) });
  else if (act === 'set') applyChange({ kind: 'set', i: Number(el.dataset.i) });
  else if (act === 'const') applyChange({ kind: 'const', i: Number(el.dataset.i) });
  else if (act === 'off') clearChange();
  else if (act === 'frame') frame();
}
// ---------- the search ----------
const box = $('q'), results = $('results');
let found = [], cursor = -1, lower = null, offsets = null, asked = false, searchTimer = 0;
let FOLDLOW = null, FILELOW = null, ROWFOLDER = null;     // names in lower case, made at the first search
const MAINROW = new Map();                      // a main theorem of the ladder -> its row
SITE.rows.forEach((row, r) => row.ids.forEach((d) => { if (!MAINROW.has(d)) MAINROW.set(d, r); }));
const SHOWN = 60;                               // how many results are listed
function closeResults() { results.hidden = true; box.setAttribute('aria-expanded', 'false'); cursor = -1; }
function allNames() {                           // the names of all declarations, once: lower case, one text per tile
  if (lower) return Promise.resolve();
  if (asked) return asked;
  const jobs = [];
  for (let k = 0; k < DTILE.length - 1; k++) jobs.push(loadNames(k));
  asked = Promise.all(jobs).then(() => {
    lower = []; offsets = [];
    for (let k = 0; k < DTILE.length - 1; k++) {
      const list = names[k].map((name) => name.toLowerCase()), starts = new Int32Array(list.length + 1);     // the starts are those of the lower case text
      for (let j = 0; j < list.length; j++) starts[j + 1] = starts[j] + list[j].length + 1;
      lower.push(list.join('\n')); offsets.push(starts);
    }
  });
  return asked;
}
// How well a name answers what was typed; less is better. The name is text[a..b), in lower case, `orig` is the name as
// it is written, `first` is the first place where the name holds what was typed, and `sep` parts the name: a dot
// for a declaration, a slash for a path, nothing for a title.
// 0: the name, or its last part, is what was typed. 1: the last part begins with it. 2: a word of the last part
// begins with it. 3: the last part holds it inside a word. 4: an earlier part is what was typed. 5: a word of an
// earlier part begins with it. 6: an earlier part holds it inside a word.
// What was typed may itself have parts (`Heat.blowup`, `Unforced/Cert`): then it ends in the last part and begins
// before it, and the grades 0 to 3 ask where it begins: at the start of a part (0 when it also ends the name, else
// 1), at the start of a word (2), or inside a word (3). The best place of the name counts.
// A word begins after a dot, a slash, an underscore, a hyphen, a space or a bracket, and at a capital after a small letter.
const BOUND = /[\s._\/(\-]/;
function gradeAt(text, a, b, q, first, orig, sep) {
  if (b - a === q.length) return 0;
  let cut = sep ? text.lastIndexOf(sep, b - 1) : -1;
  if (cut < a) cut = a - 1;
  const word = (p) => p === a || BOUND.test(text[p - 1]) || (orig[p - a] !== text[p] && orig[p - a - 1] === text[p - 1]);
  const part = (p) => p === a || (!!sep && text[p - 1] === sep);
  let best = 7;
  for (let p = first; p >= 0 && p + q.length <= b && best; p = text.indexOf(q, p + 1)) {
    const end = p + q.length;
    const g = end > cut + 1 ? ((p > cut ? p === cut + 1 : part(p)) ? (end === b ? 0 : 1) : word(p) ? 2 : 3)
      : !word(p) ? 6 : part(p) && text[end] === sep ? 4 : 5;
    if (g < best) best = g;
  }
  return best;
}
function grade(name, q, orig, sep) {            // the same for one name; -1 says that the name does not hold what was typed
  const first = name.indexOf(q);
  return first < 0 ? -1 : gradeAt(name, 0, name.length, q, first, orig, sep);
}
function search() {
  const typed = box.value.trim().toLowerCase();
  if (typed.length < 2) { closeResults(); return; }
  // A file may be asked for with its ending, and then only files are listed, also one with a name of one letter. A
  // folder or a namespace may be asked for with the slash or the dot after it; with the slash a folder is meant. A
  // module is named with dots where its path has slashes: the dots are then also read as slashes, against the
  // paths of the folders and the files. What is found so is the path itself, its last names, or a beginning of
  // its last name, and it stands after every declaration that answers as well.
  const lean = /\.lean$/.test(typed), slash = /\/$/.test(typed);
  let q = typed.replace(/\.lean$/, '').replace(/[.\/]+$/, '');
  if (q.length < 2 && !(lean && q.length)) q = typed;
  const dotted = q.indexOf('.') >= 0 && q.indexOf('/') < 0 ? q.replace(/\./g, '/') : null;
  if (!FOLDLOW) {
    FOLDLOW = FO.path.map((path, i) => (path || FO.name[i]).toLowerCase());
    ROWFOLDER = new Uint8Array(NF);
    SITE.rows.forEach((row) => { if (row.fid != null) ROWFOLDER[row.fid] = 1; });
  }
  if (filesReady && !FILELOW) FILELOW = FNAME.map((name) => name.toLowerCase());
  // The best results are kept while all names are read: a result enters only when it is better than the worst kept.
  let best = [], worst = Infinity, total = 0, order = 0;
  const byRank = (a, b) => a.rank - b.rank || a.order - b.order;
  const offer = (rank, type, id) => {
    total++;
    if (rank >= worst) return;
    best.push({ rank: rank, order: order++, type: type, id: id });
    if (best.length >= 8 * SHOWN) { best.sort(byRank); best.length = SHOWN; worst = best[SHOWN - 1].rank; }
  };
  // The order: how well the name answers; then what stands out (a main theorem of the ladder; a folder
  // of a row of the ladder, a theorem that answers a question); then the shorter name. A main theorem comes before
  // all other results when what was typed is a part of its name or begins a word of it.
  const rankOf = (g, tier, length) => g * 6000 + tier * 2000 + Math.min(length, 1999);
  // Of a folder and a file with one path the file comes first, unless the slash was typed: a file that is read
  // against its path stands a half before a folder of that length. What the dots of a module find stands after
  // the declarations of the same grade (no name has a thousand letters), the file before the folder, and the
  // folder of a row of the ladder does not stand out there.
  if (!lean) for (let i = 1; i < NF; i++) {
    let g = grade(FOLDLOW[i], q, FO.path[i] || FO.name[i], '/'), more = 0;
    if (g < 0 && dotted) { g = grade(FOLDLOW[i], dotted, FO.path[i] || FO.name[i], '/'); if (g > 1) g = -1; more = 1000.5; }
    if (g >= 0) offer(rankOf(g, (ROWFOLDER[i] && !more) || slash ? 1 : 2, FOLDLOW[i].length + more), 'folder', i);
  }
  if (FILELOW) {
    // With a slash, or with the dots of a module, what was typed is read against the path of a file. With the
    // ending, the whole of what was typed may also be a module whose last name is Lean.
    const whole = q.indexOf('/') >= 0 ? q : dotted, named = lean && typed.indexOf('/') < 0 ? typed.replace(/\./g, '/') : null;
    for (let f = 0; f < NFILE; f++) {
      if (q.length < 2) { if (FILELOW[f] === q) offer(rankOf(0, 2, 1), 'file', f); continue; }
      let g = whole === q ? -1 : grade(FILELOW[f], q, FNAME[f], '/'), length = FILELOW[f].length;
      if (g < 0 && (whole || named)) {
        const low = (FO.path[FPAR[f]] ? FOLDLOW[FPAR[f]] + '/' : '') + FILELOW[f], orig = filePath(f).slice(0, -5);
        if (whole) { g = grade(low, whole, orig, '/'); if (whole === dotted && g > 1) g = -1; length = low.length + (whole === dotted ? 1000.25 : -0.5); }
        if (g < 0 && named && grade(low, named, orig, '/') === 0) { g = 0; length = low.length + 1000.25; }
      }
      if (g >= 0) offer(rankOf(g, 2, length), 'file', f);
    }
  }
  let waiting = false;
  if (slash || lean) { /* a slash at the end means a folder and the ending means a file: no declaration is listed */ } else if (lower) {
    for (let k = 0; k < lower.length; k++) {
      const text = lower[k], starts = offsets[k], base = DTILE[k], list = names[k];
      for (let at = text.indexOf(q); at >= 0;) {
        const j = upper(starts, at), a = starts[j], b = starts[j + 1] - 1, d = base + j, g = gradeAt(text, a, b, q, at, list[j], '.');
        const main = MAINROW.has(d);
        offer(rankOf(g, main ? 0 : TAGGED.has(d) ? 1 : 2, b - a) - (main && g !== 3 && g !== 6 ? 1e6 : 0), 'decl', d);
        at = text.indexOf(q, b + 1);
      }
    }
  } else { waiting = true; allNames().then(() => { if (box.value.trim().toLowerCase() === typed) search(); }); }
  best.sort(byRank);
  found = best.slice(0, SHOWN).map((it) => {
    const id = it.id;
    if (it.type === 'folder') return { tag: 'folder', words: esc(FO.path[id] || FO.name[id]) + '/', sub: S.repos[REPO[id]].name + ', ' + counted(FO.fn[id], 'file', 'files'), node: { type: 'folder', id: id } };
    if (it.type === 'file') return { tag: 'file', words: esc(FNAME[id]) + '.lean', sub: filePath(id), node: { type: 'file', id: id } };
    const row = MAINROW.has(id) ? SITE.rows[MAINROW.get(id)] : null, path = filesReady ? filePath(fileOf(id)) : '';
    return { tag: row ? 'main theorem' : 'declaration', words: esc(nameOf(id)), sub: (row ? 'Level ' + row.level + ' of the ladder' + (row.cond ? ', ' + row.cond : '') + (path ? ', ' : '') : '') + path, node: { type: 'decl', id: id } };
  });
  results.innerHTML = found.map((it, j) => '<li role="option" data-j="' + j + '"><span class="tag">' + it.tag + '</span><span class="r1">' + it.words + '</span><span class="r2">'
    + esc(it.sub || '') + '</span></li>').join('')
    + (waiting ? '<li class="note">Loading the names of the declarations</li>' : !found.length ? '<li class="note">Nothing has this in its name</li>'
      : total > found.length ? '<li class="note">The first ' + found.length + ' of ' + fmt(total) + ' names that hold it. Type more of the name to see fewer.</li>' : '');
  results.hidden = false; box.setAttribute('aria-expanded', 'true'); cursor = -1;
}
function choose(j) {
  const it = found[j];
  if (!it) return;
  closeResults(); box.blur();
  select(it.node, { fly: true });
}
box.addEventListener('input', () => { clearTimeout(searchTimer); searchTimer = setTimeout(search, 110); });
box.addEventListener('focus', () => { if (S) allNames(); if (box.value.trim().length >= 2) search(); });
box.addEventListener('keydown', (e) => {
  if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
    e.preventDefault();
    if (!found.length) return;
    cursor = (cursor + (e.key === 'ArrowDown' ? 1 : -1) + found.length) % found.length;
    [...results.children].forEach((li, j) => li.setAttribute('aria-selected', j === cursor ? 'true' : 'false'));
    const li = results.children[cursor]; if (li) li.scrollIntoView({ block: 'nearest' });
  } else if (e.key === 'Enter') { e.preventDefault(); choose(cursor < 0 ? 0 : cursor); }
});
results.addEventListener('pointerdown', (e) => { const li = e.target.closest('li[data-j]'); if (li) { e.preventDefault(); choose(Number(li.dataset.j)); } });
document.addEventListener('pointerdown', (e) => { if (!e.target.closest('.search')) closeResults(); });

// ---------- the start ----------
let whenFiles = Promise.resolve();
function boot() {
  if (typeof DecompressionStream !== 'function') { $('status').hidden = false; $('status').textContent = 'The map needs a browser that can unpack its data; any current one can.'; return; }
  document.body.classList.add('js');
  cv.hidden = false;
  readColours(); palette();
  window.addEventListener('resize', resize);
  new MutationObserver(() => { readColours(); palette(); legend(); requestDraw(); if (!panel.hidden) showPanel(); })
    .observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });
  $('mode').addEventListener('change', () => setMode($('mode').value, mode === 'level' ? levelPick : ''));
  $('level').addEventListener('change', () => {
    const l = SITE.levels.findIndex((it) => it.level === $('level').value);
    setMode('level', $('level').value);
    if (l >= 0) loadMasks().then(() => select({ type: 'level', id: l }, { fly: true })); else if (selected && selected.type === 'level') select(null);
  });
  $('b-home').addEventListener('click', () => { select(null); home(); });
  $('b-change').addEventListener('click', () => {
    if (!panel.hidden && tab === 'change') { tab = 'node'; if (selected) showPanel(); else hidePanel(); } else { tab = 'change'; showPanel(); }
  });
  window.addEventListener('hashchange', () => readHash(false));
  status('Loading the map');
  tile('s').then((s) => {
    if (s.commit !== SITE.commit || s.version !== SITE.v) { status('This page and its data are of two measurements: load the page again'); return; }
    useSkeleton(s); setUp(); recolour(); resize(); STACK = stackBox();
    if (window.ResizeObserver) new ResizeObserver(resize).observe(stage);
    whenFiles = loadFiles();
    loadMasks().then(() => whenFiles).then(() => { if (mode === 'level') recolour(); if (!panel.hidden && tab === 'node') showNode(); });
    readHash(true);
    draw();                                     // the first picture at once, not at the next frame
    whenFiles.then(draw);
    if (document.fonts && document.fonts.ready) document.fonts.ready.then(requestDraw);
    window.bzmap = { view: view, ready: whenFiles, state: () => ({ selected: selected, mode: mode, level: levelPick, change: change && change.key, marks: MARKS ? MARKS.length : 0, lines: LINKS ? [LINKS.uses.length, LINKS.users.length] : null, loading: loading, failed: failed }),
      select: select, pick: pick, nodeOf: nodeOf, circleOf: circleOf, home: home, apply: applyKey, named: applyNamed,
      counts: () => (change ? { classes: Array.from(change.classes), rows: change.rows, hit: change.hit, depends: change.depends || null, title: change.title } : null),
      time: (n) => { const t0 = performance.now(); for (let j = 0; j < n; j++) draw(); return (performance.now() - t0) / n; } };
  }, () => status('The map did not load'));
}
boot();
})();
