/* The what-if view of the page of the constants: the script of docs/constants/index.html (scripts/site/constants.py
   writes the shared data).

   What it does. A reader gives one constant a value by hand. The script computes the best value of every constant
   and the margin of every condition twice, from the record that Lean writes (`#constants_json`, which the page
   shares with the proof graphs): once from the sources as they are, once with the value given. It writes into the
   page each value and each margin that differs, marked as a what-if value that is not certified, and says in one
   sentence what changed. Reset, and every new value, first put back what the page said. A value that Lean proves
   is never shown as a certified what-if value. The graph follows registered dependencies and marks
   the bounds and conditions whose results change in the simulation.

   How it computes. It does what `#constants_whatif` of Constants/Propagate.lean does, step by step and in the same
   floating-point arithmetic, so that the page and Lean agree: a tree is evaluated with Mathlib's conventions
   (`evalFloat`); a value replaces another when it is better by more than one part in 10^7, or as good and of a
   stronger status (`better`, `State.offer`); the free parameters of a relation are searched in the box that its
   side conditions give (`box`, `minimize`, `score`); the derivations run to a fixpoint (`fixpoint`), and with a
   value given by hand the sources of the constants that the derivations reach from it are set aside; each condition
   has the largest margin of its relations (`margins`). Two values differ when either is better than the other.

   Hand-written, no dependency, no build step, no request: it works on a page opened as a file. It is tested in a
   browser on another machine, against the values of the record and against the output of `#constants_whatif`. */
(function () {
'use strict';
const $ = (id) => document.getElementById(id);
const section = $('what-if'), data = window.bzConstantData;
if (!section || !data) return;
function element(tag, className, label) {
  const node = document.createElement(tag);
  if (className) node.className = className;
  if (label != null) node.textContent = label;
  return node;
}
// A text of the data with its formulas typeset: data.html maps such a text to its HTML (math.js typesets it).
const markup = data.html || {};
function setText(node, label) {
  if (label != null && Object.prototype.hasOwnProperty.call(markup, label)) node.innerHTML = markup[label];
  else node.textContent = label == null ? '' : label;
  return node;
}
function textElement(tag, className, label) { return setText(element(tag, className), label); }
function start(row, paper) {
const {record: R, papers, formulas, meanings, rows, locations, labels, guides, entries} = data;
const up = section.dataset.up, reference = $('cw-reference');
const referencePath = reference ? '' : up + 'constants/index.html';
const CONSTS = R.constants || [], CONDS = R.conditions || [], RELS = R.relations || [];
const LE = '\u2264', NE = '\u2260';          // two of the four relations of a side, as the record writes them; the others are < and =
const PI = 3.141592653589793;
const RANK = { proved: 0, printed: 1, estimated: 2, derived: 3, 'what-if': 4 };
const SOURCED = { printed: true, estimated: true, proved: true };      // the kinds of sources whose values count
const derivationKey = (target, name) => target + '\n' + name;
const namedDerivations = new Map(RELS.filter((rel) => rel.kind === 'derivation' && rel.name)
  .map((rel) => [derivationKey(rel.target, rel.name), rel]));
const DIR = new Map(CONSTS.map((c) => [c.id, c.direction === 'lower' ? 'lower' : 'upper']));
const dir = (id) => DIR.get(id) || 'upper';

// ---------- numbers: Constants.evalFloat ----------
function pow(x, y) {                            // C's pow, which Float.pow is: 1 when x is 1 or y is 0, also with NaN
  if (y === 0 || x === 1) return 1;
  if (x === -1 && (y === Infinity || y === -Infinity)) return 1;
  return Math.pow(x, y);
}
function ev(t, env) {                           // the value of a tree; `env` holds the values of its variables, 0 past its end
  const a = t.args || [], at = (k) => ev(a[k], env);
  switch (t.op) {
    case 'nat': case 'int': return Number(t.value);
    case 'rat': { const d = Number(t.den); return d === 0 ? 0 : Number(t.num) / d; }
    case 'pi': return PI;
    case 'e': return Math.exp(1);
    case 'var': { const v = env[t.index]; return v === undefined ? 0 : v; }
    case 'add': return at(0) + at(1);
    case 'mul': return at(0) * at(1);
    case 'sub': return at(0) - at(1);
    case 'div': { const d = at(1); return d === 0 ? 0 : at(0) / d; }
    case 'neg': return -at(0);
    case 'pow': return pow(at(0), Number(t.exponent));
    case 'sin': return Math.sin(at(0));
    case 'cos': return Math.cos(at(0));
    case 'atan': return Math.atan(at(0));
    case 'asin': return Math.asin(Math.max(-1, Math.min(1, at(0))));
    case 'acos': return Math.acos(Math.max(-1, Math.min(1, at(0))));
    case 'exp': return Math.exp(at(0));
    case 'log': { const x = at(0); return x === 0 ? 0 : Math.log(Math.abs(x)); }
    case 'sqrt': { const x = at(0); return x <= 0 ? 0 : Math.sqrt(x); }
    case 'rpow': {
      const x = at(0), y = at(1);
      if (x === 0) return y === 0 ? 1 : 0;
      if (x < 0) return Math.exp(Math.log(-x) * y) * Math.cos(y * PI);
      return pow(x, y);
    }
    default: return NaN;
  }
}
const uses = (t, j) => (t.op === 'var' ? t.index === j : (t.args || []).some((s) => uses(s, j)));

// ---------- sides, scores and the search for parameters: Side.holdsAt, Side.slack, score, box, minimize ----------
function holds(s, env) {
  const a = ev(s.lhs, env), b = ev(s.rhs, env);
  return s.rel === LE ? a <= b : s.rel === '<' ? a < b : s.rel === '=' ? a === b : s.rel === NE ? a !== b : false;
}
function slack(s, env) {
  const a = ev(s.lhs, env), b = ev(s.rhs, env);
  return s.rel === LE || s.rel === '<' ? b - a : s.rel === '=' ? -Math.abs(b - a) : Math.abs(b - a);
}
const closes = (s, m) => (s.rel === LE || s.rel === '=' ? 0 <= m : 0 < m);     // Side.closes
function score(rel, d, env) {                   // what the search makes small: infinite where a side condition fails
  const sides = rel.sides || [];
  for (let k = 0; k < sides.length; k++) if (k !== rel.closing && !holds(sides[k], env)) return Infinity;
  if (rel.kind === 'derivation') {
    const y = rel.output ? ev(rel.output, env) : 0;
    return !isFinite(y) ? Infinity : d === 'upper' ? y : -y;
  }
  if (rel.closing == null || !sides[rel.closing]) return Infinity;
  const m = slack(sides[rel.closing], env);
  return isFinite(m) ? -m : Infinity;
}
function box(rel, params, env) {                // the bounds of each parameter that its side conditions give
  const free = (t) => !params.some((j) => uses(t, j)), lo = [], hi = [];
  const width = (x) => 1000 * Math.max(1, Math.abs(x));
  for (const i of params) {
    let a = -Infinity, b = Infinity;
    for (const s of rel.sides || []) {
      if (s.rel === NE) continue;
      if (s.lhs.op === 'var' && s.lhs.index === i && free(s.rhs)) { const v = ev(s.rhs, env); b = Math.min(b, v); if (s.rel === '=') a = Math.max(a, v); }
      if (s.rhs.op === 'var' && s.rhs.index === i && free(s.lhs)) { const v = ev(s.lhs, env); a = Math.max(a, v); if (s.rel === '=') b = Math.min(b, v); }
    }
    if (isFinite(a) && isFinite(b)) { lo.push(a); hi.push(b); }
    else if (isFinite(a)) { lo.push(a); hi.push(a + width(a)); }
    else if (isFinite(b)) { lo.push(b - width(b)); hi.push(b); }
    else { lo.push(-1000); hi.push(1000); }
  }
  return [lo, hi];
}
function minimize(f, lo, hi) {                  // from the centre, four rounds over the axes: a scan of 65 points, then a golden section
  const m = lo.length, log = (i) => 0 < lo[i] && 100 * lo[i] < hi[i];
  const point = (i, u) => (log(i) ? lo[i] * pow(hi[i] / lo[i], u) : lo[i] + (hi[i] - lo[i]) * u);
  const with_ = (p, i, x) => { const q = p.slice(); q[i] = x; return q; };
  let p = lo.map((_, i) => point(i, 0.5)), best = f(p);
  for (let round = 0; round < (m === 0 ? 0 : 4); round++) {
    for (let i = 0; i < m; i++) {
      let found = null;
      for (let k = 0; k < 65; k++) {
        const u = k / 64, v = f(with_(p, i, point(i, u)));
        if (v < best) { best = v; found = u; }
      }
      if (found === null) continue;
      p = with_(p, i, point(i, found));
      let a = Math.max(0, found - 1 / 64), b = Math.min(1, found + 1 / 64);
      for (let step = 0; step < 40; step++) {
        const c = b - 0.6180339887 * (b - a), d = a + 0.6180339887 * (b - a);
        const fc = f(with_(p, i, point(i, c))), fd = f(with_(p, i, point(i, d)));
        if (fc < best) { best = fc; p = with_(p, i, point(i, c)); }
        if (fd < best) { best = fd; p = with_(p, i, point(i, d)); }
        if (fc < fd) b = d; else a = c;
      }
    }
  }
  return [p, best];
}

// ---------- the fixpoint: better, State.offer, evaluate, Web.downstream, fixpoint, margins ----------
function better(d, a, b) {
  const tol = 1e-7 * Math.abs(b) + 1e-300;
  return d === 'upper' ? a < b - tol : b + tol < a;
}
function offer(st, v) {                         // keep the value when it is better, or as good and of a stronger status
  const d = dir(v.constant), cur = st.get(v.constant);
  const keep = !cur || better(d, v.num, cur.num) || (!better(d, cur.num, v.num) && RANK[v.status] < RANK[cur.status]);
  if (keep) st.set(v.constant, v);
  return keep;
}
function evaluate(rel, st) {                    // the relation at the best values of its inputs; null when it gives nothing
  const vars = rel.variables || [], base = vars.map(() => 0), used = [];
  for (const inp of rel.inputs || []) {
    const v = st.get(inp.constant);
    if (!v) return null;
    used.push(v);
    if (inp.variable != null && inp.variable < base.length) base[inp.variable] = v.num;
    if (inp.fixed) {
      const need = inp.fixed.expr ? ev(inp.fixed.expr, []) : typeof inp.fixed.value === 'number' ? inp.fixed.value : NaN;
      if (!(dir(inp.constant) === 'upper' ? v.num <= need : need <= v.num)) return null;
    }
  }
  const params = [];
  vars.forEach((v, i) => { if (v.constant == null) params.push(i); });
  const d = rel.kind === 'derivation' ? dir(rel.target) : 'upper';
  const fill = (p) => { const full = base.slice(); params.forEach((i, j) => { full[i] = p[j]; }); return full; };
  const lohi = box(rel, params, fill(params.map(() => 0)));
  const found = minimize((p) => score(rel, d, fill(p)), lohi[0], lohi[1]), s = found[1];
  if (!isFinite(s)) return null;
  return { inputs: used, params: params.map((i, j) => [i, found[0][j]]), value: rel.kind === 'derivation' && d === 'upper' ? s : -s };
}
function downstream(c) {                        // the constants that the derivations reach from c, other than c
  const reached = [];
  for (let n = 0; n <= CONSTS.length; n++) {
    let changed = false;
    for (const rel of RELS) {
      if (rel.kind !== 'derivation' || rel.target === c || reached.includes(rel.target)) continue;
      if ((rel.inputs || []).some((i) => i.constant === c || reached.includes(i.constant))) { reached.push(rel.target); changed = true; }
    }
    if (!changed) break;
  }
  return reached;
}
const sourceValue = (s) => (s.expr ? ev(s.expr, []) : typeof s.value === 'number' ? s.value : NaN);
function fixpoint(over) {                       // the best value of every constant; `over` is {id, x}, a value given by hand
  const st = new Map(), aside = over ? downstream(over.id) : [];
  for (const c of CONSTS) {
    if (over && (c.id === over.id || aside.includes(c.id))) continue;
    for (const s of c.sources || []) {
      if (!SOURCED[s.kind]) continue;
      const x = sourceValue(s);
      const rel = s.via && namedDerivations.get(derivationKey(c.id, s.via.relation));
      if (isFinite(x)) offer(st, { constant: c.id, num: x, status: s.kind, rel });
    }
  }
  if (over) offer(st, { constant: over.id, num: over.x, status: 'what-if' });
  for (let round = 0; round < 100; round++) {
    let changed = false;
    for (const rel of RELS) {
      if (rel.kind !== 'derivation' || (over && rel.target === over.id)) continue;
      const e = evaluate(rel, st);
      if (!e) continue;
      const status = e.inputs.some((v) => v.status === 'what-if') ? 'what-if' : 'derived';
      if (offer(st, { constant: rel.target, num: e.value, status: status, rel: rel })) changed = true;
    }
    if (!changed) break;
  }
  return st;
}
function margins(st) {                          // of each condition, the largest margin of its relations, or null
  return CONDS.map((k) => {
    let best = null;
    for (const rel of RELS) {
      if (rel.kind !== 'condition' || rel.target !== k.id) continue;
      const e = evaluate(rel, st);
      if (e && (best === null || best.value < e.value)) best = { value: e.value, rel: rel };
    }
    return best;
  });
}
const same = (a, b) => (a == null ? b == null : b != null && !better('upper', a, b) && !better('upper', b, a));

// ---------- the page ----------
function shown(x, digits = 6) {                 // [text, LaTeX, HTML]
  if (!isFinite(x)) return [String(x), String(x), String(x)];
  if (x === 0) return ['0', '0', '0'];
  const r = Number(Math.abs(x).toPrecision(digits)), e = r.toExponential(), cut = e.indexOf('e');
  const size = Number(e.slice(cut + 1)), mantissa = e.slice(0, cut), sign = x < 0 ? '-' : '', minus = x < 0 ? '&minus;' : '';
  if (size >= -4 && size < 6) return [sign + r, sign + r, minus + r];
  return [sign + mantissa + 'e' + size, sign + mantissa + ' \\times 10^{' + size + '}',
    minus + mantissa + ' &times; 10<sup>' + (size < 0 ? '&minus;' + -size : size) + '</sup>'];
}
function comparisonDigits(before, after) {
  let digits = 6;
  if (before != null && after != null && !same(before, after)) {
    while (digits < 16 && shown(before, digits)[0] === shown(after, digits)[0]) digits++;
  }
  return digits;
}
function cell(x, status, before) {              // the HTML of a cell of the view: the value, what it was, and its status
  const digits = comparisonDigits(before, x);
  const formatted = x == null ? null : shown(x, digits);
  const now = formatted ? '<span class="tex"><span data-latex="' + formatted[1] + '">' + formatted[2] + '</span></span>' : '&mdash;';
  return now + '<small class="cw-was">before: ' + (before == null ? 'none' : shown(before, digits)[2]) + '</small><small class="cw-status">' + status + '</small>';
}
function parse(text) {                          // a decimal, e-notation or p/q; null when it is none of these
  const one = /^[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?$/;
  const parts = text.replace(/\u2212/g, '-').replace(/\s+/g, '').split('/');
  if (parts.length > 2 || !parts.every((p) => one.test(p))) return null;
  const x = parts.length === 2 ? Number(parts[0]) / Number(parts[1]) : Number(parts[0]);
  return isFinite(x) ? x : null;
}
const pick = $('cw-pick'), field = $('cw-value'), said = $('cw-said');
const summaryBox = $('cw-summary'), dependencies = $('cw-dependencies');
if (!pick || !field || !said) return;
function rowsBy(attr) {
  const out = new Map();
  for (const tr of document.querySelectorAll('tr[' + attr + ']')) {
    const id = tr.getAttribute(attr);
    if (!out.has(id)) out.set(id, []);
    out.get(id).push(tr);
  }
  return out;
}
const CROWS = rowsBy('data-constant'), KROWS = rowsBy('data-condition');
const BASE = fixpoint(null), BASEM = margins(BASE);
const graph = $('cw-graph'), scroll = $('cw-scroll'), inspector = $('cw-inspector');
const pan = $('cw-pan'), panBack = $('cw-pan-back'), panForward = $('cw-pan-forward');
function updatePan() {
  const remaining = scroll.scrollWidth - scroll.clientWidth - scroll.scrollLeft;
  pan.hidden = scroll.scrollWidth <= scroll.clientWidth + 1;
  panBack.disabled = scroll.scrollLeft <= 1;
  panForward.disabled = remaining <= 1;
}
panBack.addEventListener('click', () => scroll.scrollBy(-scroll.clientWidth * 0.8, 0));
panForward.addEventListener('click', () => scroll.scrollBy(scroll.clientWidth * 0.8, 0));
scroll.addEventListener('scroll', updatePan, { passive: true });
new ResizeObserver(updatePan).observe(scroll);
const constKey = (id) => 'c-' + id, condKey = (id) => 'k-' + id;
const nodes = new Map([
  ...CONSTS.map((c) => [constKey(c.id), { item: c, kind: 'constant' }]),
  ...CONDS.map((k, index) => [condKey(k.id), { item: k, kind: 'condition', index }])
]);
function optionName(id) {
  if (labels[id]) return labels[id];
  const description = nodes.get(constKey(id)).item.text.split(': ', 1)[0].replace(/^the /i, '');
  const title = description.charAt(0).toUpperCase() + description.slice(1);
  return title.length > 60 ? title.slice(0, 57) + '\u2026' : title;
}
const outgoing = new Map(), incoming = new Map();
for (const rel of RELS) {
  const to = rel.kind === 'condition' ? condKey(rel.target) : constKey(rel.target);
  if (!incoming.has(to)) incoming.set(to, []);
  incoming.get(to).push(rel);
  for (const {constant} of rel.inputs) {
    const from = constKey(constant);
    if (!outgoing.has(from)) outgoing.set(from, new Map());
    const targets = outgoing.get(from);
    if (!targets.has(to)) targets.set(to, new Set());
    targets.get(to).add(rel);
  }
}

const passes = (margin) => margin == null ? null : closes(margin.rel.sides[margin.rel.closing], margin.value);
function mathValue(value, missing = '\u2014', digits = 6) {
  if (value == null) return document.createTextNode(missing);
  const [plain, latex] = shown(value, digits);
  const span = element('span', null, plain);
  span.dataset.latex = latex;
  return span;
}
function dependencyTrace(root) {
  const distance = new Map([[root, 0]]), edges = [], indegree = new Map();
  for (const [from, depth] of distance) {
    for (const [to, relations] of outgoing.get(from) || []) {
      if (to === root) continue;
      edges.push({from, to, relations});
      indegree.set(to, (indegree.get(to) || 0) + 1);
      if (!distance.has(to)) distance.set(to, depth + 1);
    }
  }
  // Acyclic dependencies can be laid out with every arrow pointing forward.
  const ready = [root], longest = new Map([[root, 0]]);
  for (const from of ready) {
    for (const to of (outgoing.get(from) || new Map()).keys()) {
      if (to === root) continue;
      longest.set(to, Math.max(longest.get(to) || 0, longest.get(from) + 1));
      indegree.set(to, indegree.get(to) - 1);
      if (indegree.get(to) === 0) ready.push(to);
    }
  }
  const columns = [];
  for (const [key, depth] of (ready.length === distance.size ? longest : distance)) {
    (columns[depth] ||= []).push(key);
  }
  return { columns, edges, size: distance.size };
}

const card = { width: 188, height: 78, gapX: 55, gapY: 15, inset: 16, top: 54 };
let trace, selected, scenario;
const boxes = new Map();
const canvas = element('canvas');
canvas.setAttribute('aria-hidden', 'true');
function buildGraph(root) {
  trace = { root, ...dependencyTrace(root) };
  boxes.clear();
  graph.replaceChildren(canvas);
  graph.style.setProperty('--cw-card-width', card.width + 'px');
  graph.style.setProperty('--cw-card-height', card.height + 'px');
  const rows = Math.max(...trace.columns.map((column) => column.length), 3);
  const rowHeight = card.height + card.gapY, columnWidth = card.width + card.gapX;
  trace.width = card.inset * 2 + card.width + (trace.columns.length - 1) * columnWidth;
  trace.height = card.top + rows * rowHeight + 15;
  graph.style.width = trace.width + 'px';
  graph.style.height = trace.height + 'px';
  trace.columns.forEach((column, depth) => {
    const left = card.inset + depth * columnWidth;
    const heading = element('span', 'cw-stage-label', depth ? 'Calculation ' + depth : 'Input');
    heading.style.left = left + 'px';
    graph.append(heading);
    column.forEach((key, row) => {
      const top = card.top + (row + (rows - column.length) / 2) * rowHeight;
      const button = element('button', 'cw-node');
      button.type = 'button';
      button.dataset.node = key;
      button.title = nodes.get(key).item.text;
      button.style.left = left + 'px';
      button.style.top = top + 'px';
      const id = nodes.get(key).item.id;
      const label = textElement('span', 'cw-node-id', labels[id] || id);
      const value = element('span', 'cw-node-value');
      const status = element('span', 'cw-node-state');
      button.append(label, value, status);
      button.addEventListener('click', () => {
        $('cw-bound-details').open = true;
        inspect(key);
      });
      boxes.set(key, { button, value, status, left, top, depth });
      graph.append(button);
    });
  });
  selected = root;
  scroll.scrollTo(0, 0);
  updatePan();
  if (dependencies) {
    dependencies.hidden = trace.size < 2;
    dependencies.open = false;
  }
}

function result(key) {
  const { item, kind, index } = nodes.get(key);
  const condition = kind === 'condition';
  const base = condition ? BASEM[index] : BASE.get(item.id);
  const next = scenario ? (condition ? scenario.margins[index] : scenario.values.get(item.id)) : base;
  const before = condition ? base?.value : base?.num;
  const after = condition ? next?.value : next?.num;
  const pass = condition ? passes(next) : null;
  const changed = !same(before, after) || (condition && passes(base) !== pass);
  const failed = changed && (after == null || pass === false);
  return { before, after, pass, changed, failed, base, next };
}

function drawEdges() {
  if (!trace) return;
  const scale = Math.min(devicePixelRatio || 1, 2);
  canvas.width = trace.width * scale;
  canvas.height = trace.height * scale;
  canvas.style.width = trace.width + 'px';
  canvas.style.height = trace.height + 'px';
  const ctx = canvas.getContext('2d');
  if (!ctx) return;
  ctx.scale(scale, scale);
  const style = getComputedStyle(section);
  const palette = {
    quiet: style.getPropertyValue('--cw-quiet').trim(),
    active: style.getPropertyValue('--accent-ink').trim(),
    failed: style.getPropertyValue('--crit').trim()
  };
  const edges = trace.edges.map((edge) => {
    const source = result(edge.from), target = result(edge.to);
    const active = source.changed && target.changed &&
      (edge.relations.has(target.next?.rel) || edge.relations.has(target.base?.rel));
    return { ...edge, active, failed: target.failed };
  }).sort((a, b) => Number(a.active) - Number(b.active));
  for (const [index, { from, to, active, failed }] of edges.entries()) {
    const a = boxes.get(from), b = boxes.get(to);
    const ax = a.left + card.width + 2, ay = a.top + card.height / 2;
    const bx = b.left - 3, by = b.top + card.height / 2;
    const color = active ? (failed ? palette.failed : palette.active) : palette.quiet;
    ctx.strokeStyle = ctx.fillStyle = color;
    ctx.lineWidth = active ? 2 : 1.1;
    ctx.setLineDash(active ? [] : [4, 3]);
    ctx.beginPath();
    ctx.moveTo(ax, ay);
    if (b.depth === a.depth + 1) {
      const mid = (ax + bx) / 2;
      ctx.bezierCurveTo(mid, ay, mid, by, bx, by);
    } else {
      const lane = b.depth > a.depth ? card.top - 7 - 3 * (index % 4) : trace.height - 9 - 3 * (index % 4);
      const leave = ax + 8 + 3 * (index % 4), enter = bx - 8 - 3 * (index % 4);
      ctx.bezierCurveTo(leave, ay, leave, lane, leave + 5, lane);
      ctx.lineTo(enter - 5, lane);
      ctx.bezierCurveTo(enter, lane, enter, by, bx, by);
    }
    ctx.stroke();
    ctx.beginPath();
    ctx.moveTo(bx + 1, by);
    ctx.lineTo(bx - 6, by - 3.5);
    ctx.lineTo(bx - 6, by + 3.5);
    ctx.fill();
  }
}

const qualifier = {
  proved: 'Proved in Lean', printed: 'Printed in a paper', estimated: 'Estimated',
  derived: 'Derived from the registered inputs'
};
function leanSource(source, label) {
  const link = element('a', null, label);
  link.href = 'https://github.com/lean-dojo/BlowupZoo/blob/main/' + source.file + '#L' + source.line;
  return link;
}

function proofLocation(location) {
  const place = location.basis === 'paper' ? 'Paper reference in step '
    : location.exact ? 'Proof step ' : 'Source file in step ';
  const link = element('a', null, place +
    location.step.slice(5) + ' \u00b7 ' + location.title);
  link.href = up + 'proofs/' + location.proof + '/index.html#' + location.step;
  link.addEventListener('click', (event) => {
    if (event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
    if (location.proof === section.dataset.proof) {
      event.preventDefault();
      document.dispatchEvent(new CustomEvent('bz-constant-proof-step', {detail: location.step}));
    } else if (link.pathname === window.location.pathname && dialog?.open) dialog.close();
  });
  const row = element('li');
  row.append(link);
  if (location.lean) {
    const lean = element('div', 'cw-passages');
    lean.append(leanSource(location.lean, location.lean.name));
    if (location.in_proof) lean.append(element('small', null, 'In the Lean proof dependency closure'));
    row.append(lean);
  }
  if (location.paper.length) {
    const passages = element('div', 'cw-passages');
    for (const [label, url] of location.paper) {
      const paperLink = element('a', null, location.basis === 'context' ? 'Paper context' : label);
      paperLink.href = url;
      passages.append(paperLink);
    }
    row.append(passages);
  }
  return row;
}

function inspect(key) {
  selected = key;
  for (const [id, {button}] of boxes) button.setAttribute('aria-pressed', String(id === key));
  const {item} = nodes.get(key);
  const info = result(key);
  const root = key === trace.root;
  inspector.replaceChildren();
  if (!root) inspector.append(textElement('h3', null, labels[item.id] || item.id));
  if (!root || proofGuide()?.bounds[item.id]?.text) {
    const meaning = element('p');
    meaning.innerHTML = meanings[item.id];
    inspector.append(meaning);
  }
  const used = info.next?.rel || info.base?.rel;
  const sources = used ? [used] : incoming.get(key) || [];
  if (sources.length) {
    const list = element('ul');
    for (const relation of sources) {
      const line = element('li');
      const link = relation.name ? leanSource(relation, relation.name) : element('a', null, 'Registered formula');
      if (!relation.name) link.href = referencePath + '#r-' + relation.index;
      const inputs = [...new Set(relation.inputs.map((input) => optionName(input.constant)))];
      const typeset = formulas[relation.index];
      if (typeset) {
        const calculation = element('div', 'cw-formula');
        calculation.innerHTML = typeset.output;
        line.append(calculation);
        if (typeset.sides.length) {
          const assumptions = element('div', 'cw-formula');
          assumptions.innerHTML = 'Requires ' + typeset.sides.join(', ');
          line.append(assumptions);
        }
      }
      if (!typeset && inputs.length) line.append(element('div', null, 'Uses ' + inputs.join(', ')));
      if (relation.citation) line.append(textElement('div', null, relation.citation));
      line.append(link);
      list.append(line);
    }
    inspector.append(list);
  }
  const citations = locations[item.id] || [];
  if (!root && (!dock || !info.changed) && citations.length) {
    const list = element('ul');
    for (const citation of citations) list.append(proofLocation(citation));
    inspector.append(list);
  }
  if (!citations.some(place => place.basis === 'paper')) {
    const printed = [...new Set((item.sources || []).map(source => source.citation).filter(Boolean))];
    for (const citation of printed) inspector.append(textElement('p', null, citation));
  }
  const links = element('div', 'cw-passages');
  const record = element('a', null, 'Constant reference');
  record.href = referencePath + '#' + encodeURIComponent(key);
  links.append(leanSource(item, 'Lean registration'), record);
  inspector.append(links);
}

function reportImpact() {
  if (!dock || dock.hidden || !trace) return;
  const matches = [];
  for (const key of boxes.keys()) {
    const info = result(key), root = key === trace.root;
    if (!root && !info.changed) continue;
    const {item, kind} = nodes.get(key);
    const state = root ? 'input' : info.failed ? 'failed' : 'changed';
    const isAllowance = item.id === 'eulerR3.exteriorRoom' || item.id === 'eulerR3.pressureRoom';
    const label = root ? (info.changed ? 'Edited input' : 'Selected bound')
      : kind === 'condition' ? (info.pass == null ? 'Check unavailable' : info.failed ? 'Check fails' : 'Margin changed')
        : info.failed ? 'Bound unavailable' : 'Bound changed';
    const digits = comparisonDigits(info.before, info.after);
    const display = (value) => value == null ? 'unavailable' : shown(value, digits)[0];
    const allowance = (value) => value == null ? 'unavailable'
      : value < 0 ? display(-value) + ' over' : display(value) + ' remaining';
    const value = isAllowance ? allowance : display;
    const change = info.changed ? (root ? value(info.after) : value(info.before) + ' \u2192 ' + value(info.after)) : '';
    for (const location of locations[item.id] || []) {
      if (location.proof === section.dataset.proof) {
        matches.push({step: location.step, name: labels[item.id] || item.id, state, label, exact: location.exact, change,
          passage: ['paper', 'context'].includes(location.basis) ? location.paper[0] : null,
          context: location.basis === 'context'});
      }
    }
  }
  document.dispatchEvent(new CustomEvent('bz-constant-impact', {detail: matches}));
}

function drawResults() {
  const resetExample = $('cw-guide-reset');
  if (resetExample) resetExample.hidden = !scenario;
  const potential = $('cw-potential');
  if (potential) potential.hidden = Boolean(scenario);
  summaryBox.hidden = !scenario;
  summaryBox.classList.remove('cw-quiet-status');
  for (const [key, box] of boxes) {
    const { before, after, pass, changed, failed } = result(key);
    const root = key === trace.root;
    const condition = nodes.get(key).kind === 'condition';
    const digits = comparisonDigits(before, after);
    const current = mathValue(after, condition ? 'No margin' : 'No bound', digits);
    box.value.replaceChildren(...(changed ? [mathValue(before, undefined, digits), ' \u2192 ', current] : [current]));
    box.status.textContent = root ? '' : condition ? (pass == null ? 'Check unavailable' : pass ? 'Check passes' : 'Check fails')
      : after == null ? 'Bound unavailable' : '';
    box.status.hidden = !box.status.textContent;
    box.button.classList.toggle('edited', root);
    box.button.classList.toggle('changed', changed && !root);
    box.button.classList.toggle('failed', failed);
  }
  drawEdges();
  inspect(selected);
  reportImpact();
}

const saved = [];                               // the cells that the view wrote: [row, cell, what the cell held]
function restore() {                            // put back what the page said
  while (saved.length) {
    const s = saved.pop();
    s[1].innerHTML = s[2];
    s[0].classList.remove('cw-changed');
    if (!s[0].classList.length) s[0].removeAttribute('class');
  }
}
function write(rows, selector, html) {
  for (const tr of rows || []) {
    const td = tr.querySelector(selector);
    if (!td) continue;
    saved.push([tr, td, td.innerHTML]);
    td.innerHTML = html;
    tr.classList.add('cw-changed');
  }
}
const plural = (n, one, many) => n + ' ' + (n === 1 ? one : many);
function reset() {
  restore();
  scenario = null;
  field.value = '';
  field.removeAttribute('aria-invalid');
  if (!pick.value) return;
  const root = constKey(pick.value);
  if (!trace || trace.root !== root) buildGraph(root);
  said.textContent = '';
  drawResults();
}
function run() {
  const id = pick.value, x = parse(field.value);
  if (!DIR.has(id)) return;
  if (x === null) {
    field.setAttribute('aria-invalid', 'true');
    summaryBox.hidden = false;
    summaryBox.classList.remove('cw-quiet-status');
    said.textContent = 'Enter a number such as 0.125, 1e-5, or 1/8.' +
      (scenario ? ' The graph shows the last valid edit.' : '');
    field.focus();
    return;
  }
  field.removeAttribute('aria-invalid');
  if (BASE.get(id)?.num === x) {
    reset();
    field.value = String(x);
    said.textContent = 'This is the current bound.';
    summaryBox.hidden = false;
    return;
  }
  const root = constKey(id);
  if (!trace || trace.root !== root) buildGraph(root);
  if (scenario?.id === id && scenario.x === x) { said.textContent = scenario.summary; drawResults(); return; }
  restore();
  const what = fixpoint({ id, x }), after = margins(what);
  let values = 0, moved = 0, lost = 0, broken = 0;
  for (const c of CONSTS) {
    const a = BASE.get(c.id), b = what.get(c.id);
    if (same(a ? a.num : null, b ? b.num : null)) continue;
    if (c.id !== id) { values++; if (!b) lost++; }
    write(CROWS.get(c.id), 'td.cw-best', cell(b ? b.num : null, b ? 'what-if, not certified' : 'what-if, no value', a ? a.num : null));
  }
  CONDS.forEach((k, j) => {
    const a = BASEM[j], b = after[j];
    const beforePass = passes(a), afterPass = passes(b);
    if (same(a?.value, b?.value) && beforePass === afterPass) return;
    moved++;
    if (afterPass === false && beforePass !== false) broken++;
    write(KROWS.get(k.id), 'td.cw-margin', cell(b?.value, !b ? 'what-if, no margin' : afterPass ? 'what-if, not certified' : 'what-if, does not close', a?.value));
  });
  const parts = [];
  if (values > lost) parts.push(plural(values - lost, 'downstream bound changed', 'downstream bounds changed'));
  if (lost) parts.push(plural(lost, 'bound can no longer be derived', 'bounds can no longer be derived'));
  if (moved > broken) parts.push(plural(moved - broken, 'check margin changed', 'check margins changed'));
  if (broken) parts.push(plural(broken, 'check exceeds its limit', 'checks exceed their limits'));
  const summary = parts.length ? parts.join(' \u00b7 ')
    : 'No downstream estimates changed.';
  scenario = { id, x, values: what, margins: after, summary };
  said.textContent = summary;
  drawResults();
}
function hint() {
  const baseline = BASE.get(pick.value);
  field.placeholder = baseline ? shown(baseline.num)[0] : 'No baseline value';
}
const demos = {
  examples: { id: 'powerode.plow', value: 1 },
  'alpoge-buckmaster-forced': { id: 'fb.curve', value: 7 },
  'chen-hou-boundary': { id: 'bb.cw', value: -1 },
  'hou-wang-yang': { id: 'hwy.Qmin', value: 0.001 },
  'alpoge-buckmaster-navier-stokes': { id: 'ab.keep', value: 0.07 }
};
const paperButtons = new Map();
let eligible = papers, activeRow = null;
const paperFor = (id) => eligible.find((paper) => paper.constants.includes(id));
let activePaper;
const guide = $('cw-guide');
const editor = $('cw-advanced');
const proofGuide = () => guides[activePaper?.proof || activePaper?.id];

function scrollToResult() {
  if (!matchMedia('(max-width: 760px)').matches || field.hasAttribute('aria-invalid')) return;
  const target = summaryBox.classList.contains('cw-quiet-status') ? $('cw-proof-impact') : summaryBox;
  const panel = dock || dialog;
  if (!panel) {
    target.scrollIntoView({block: 'start'});
    return;
  }
  const header = panel.querySelector('header');
  panel.scrollTop += target.getBoundingClientRect().top - panel.getBoundingClientRect().top - header.offsetHeight - 8;
}

function trialButton(label, value) {
  const button = element('button', null, label);
  button.type = 'button';
  button.addEventListener('click', () => {
    field.value = String(value);
    run();
    scrollToResult();
  });
  return button;
}

function showBoundGuide() {
  const id = pick.value;
  const bound = proofGuide()?.bounds[id];
  const value = BASE.get(id);
  const paperLink = $('cw-paper-source');
  if (paperLink) {
    const choices = entries[id] || [];
    const entry = choices.includes(activePaper.entry) ? activePaper.entry : choices[0] || activePaper.entry;
    paperLink.href = up + 'zoo/' + entry + '.html#references';
  }
  const baseline = element('small', 'cw-baseline', value ? 'Current ' + dir(id) + ' bound ' : 'No numerical baseline recorded');
  if (value) baseline.append(mathValue(value.num), ' \u00b7 ' + qualifier[value.status]);
  const explanation = element('p');
  if (bound?.text) setText(explanation, bound.text);
  else explanation.innerHTML = meanings[id];
  explanation.id = 'cw-guide-explanation';
  guide.hidden = false;
  guide.replaceChildren(baseline, explanation);
  if (bound?.note) guide.append(textElement('small', 'cw-guide-note', bound.note));
  const outputs = [...(outgoing.get(constKey(id))?.keys() || [])].map(key => {
    const {item} = nodes.get(key);
    return labels[item.id] || item.text.split(': ', 1)[0].replace(/^the /i, '');
  });
  let potential;
  if (outputs.length && bound?.value == null) {
    const listed = outputs.slice(0, 2);
    if (outputs.length > 2) listed.push(plural(outputs.length - 2, 'other check or bound', 'other checks or bounds'));
    potential = element('small', 'cw-guide-note', 'Used to calculate ' + new Intl.ListFormat('en').format(listed) + '.');
  } else if (!outputs.length) {
    potential = element('small', 'cw-guide-note', 'This bound has no downstream formula in the explorer.');
  }
  if (potential) {
    potential.id = 'cw-potential';
    guide.append(potential);
  }
  if (!dock) {
    const location = (locations[id] || []).find(step => step.proof === activePaper.proof);
    if (location) {
      const reading = element('ul', 'cw-guide-location');
      reading.append(proofLocation(location));
      guide.append(reading);
    }
  }
  const demo = demos[activePaper.id];
  const trial = bound?.value ?? (demo?.id === id ? demo.value : suggestedValue(id, value));
  if (trial != null) guide.append(trialButton('Try ' + shown(trial)[0], trial));
  const resetExample = element('button', 'cw-guide-reset', 'Reset edit');
  resetExample.type = 'button';
  resetExample.id = 'cw-guide-reset';
  resetExample.hidden = !scenario;
  resetExample.addEventListener('click', reset);
  guide.append(resetExample);
}

const suggestions = new Map();
function suggestedValue(id, baseline) {
  if (suggestions.has(id)) return suggestions.get(id);
  if (!baseline || trace.size < 2) return null;
  const {num} = baseline;
  const direction = dir(id) === 'upper' ? 1 : -1;
  const delta = direction * (Math.abs(num) || 1);
  const keys = trace.columns.flat().slice(1);
  for (const scale of [0.5, 1, 4, 20]) {
    const candidate = Number((num + scale * delta).toPrecision(5));
    if (!Number.isFinite(candidate)) continue;
    const state = fixpoint({id, x: candidate}), checks = margins(state);
    const changed = keys.some(key => {
      const {item, kind, index} = nodes.get(key);
      return kind === 'constant' ? !same(BASE.get(item.id)?.num, state.get(item.id)?.num)
        : !same(BASEM[index]?.value, checks[index]?.value) || passes(BASEM[index]) !== passes(checks[index]);
    });
    if (changed) {
      suggestions.set(id, candidate);
      return candidate;
    }
  }
  suggestions.set(id, null);
  return null;
}

function choosePaper(paper, id) {
  activePaper = paper;
  for (const [key, button] of paperButtons) button.setAttribute('aria-pressed', String(key === paper.id));
  const demo = demos[paper.id];
  const hasDemo = demo && paper.constants.includes(demo.id);
  const guided = proofGuide();
  let starting = paper.constants.includes(id) ? id : undefined;
  if (!starting && guided && paper.constants.includes(guided.start)) starting = guided.start;
  if (!starting && hasDemo) starting = demo.id;
  const hasStartingBound = Boolean(starting);
  const groups = new Map();
  if (!guided) {
    groups.set('Feeds other bounds or conditions', element('optgroup'));
    groups.set('Other bounds', element('optgroup'));
  }
  let most = -1;
  const options = guided ? [...Object.keys(guided.bounds).filter(key => paper.constants.includes(key)),
    ...paper.constants.filter(key => !guided.bounds[key])] : paper.constants;
  for (const key of options) {
    const size = dependencyTrace(constKey(key)).size;
    if (!hasStartingBound && size > most) { starting = key; most = size; }
    const option = element('option', null, optionName(key));
    option.value = key;
    const name = guided?.bounds[key]?.group || (size > 1 ? 'Feeds other bounds or conditions' : 'Other bounds');
    if (!groups.has(name)) groups.set(name, element('optgroup'));
    groups.get(name).append(option);
  }
  pick.replaceChildren(...Array.from(groups).flatMap(([name, group]) => {
    group.label = name;
    return group.children.length ? [group] : [];
  }));
  pick.value = starting || pick.options[0].value;
  if (!dock) {
    const context = $('cw-context');
    setText(context, paper.label);
    context.hidden = eligible.length > 1;
    const links = $('cw-paper-links');
    links.replaceChildren();
    if (paper.entry) {
      const link = element('a', null, paper.id === 'examples' ? 'Result and sources' : 'Paper and sources');
      link.id = 'cw-paper-source';
      links.append(link);
    }
    if (paper.proof &&
        new URL(up + 'proofs/' + paper.proof + '/index.html', location.href).pathname !== location.pathname) {
      const link = element('a', null, 'Open proof graph');
      link.href = up + 'proofs/' + paper.proof + '/index.html';
      links.append(link);
    }
  }
  for (const details of [editor, $('cw-bound-details')]) {
    if (details) details.open = false;
  }
  hint();
  reset();
  showBoundGuide();
}
function chooseRow(row, requested, id = '') {
  if (row === activeRow) return;
  const scope = rows[row];
  activeRow = row;
  eligible = scope ? papers.flatMap((paper) => {
    const constants = paper.constants.filter((id) => scope.constants.includes(id));
    if (!constants.length) return [];
    const entry = scope.entries.includes(paper.entry) ? paper.entry : scope.entries[0];
    const label = paper.id === 'examples' ? scope.label : paper.label;
    return [{...paper, constants, entry, label, proof: scope.proof}];
  }) : papers;
  const tabs = $('cw-papers');
  tabs.replaceChildren();
  paperButtons.clear();
  tabs.hidden = eligible.length < 2;
  for (const paper of eligible) {
    const button = textElement('button', null, paper.label);
    button.type = 'button';
    button.addEventListener('click', () => choosePaper(paper));
    tabs.append(button);
    paperButtons.set(paper.id, button);
  }
  const initial = paperFor(id) || eligible.find((paper) => paper.id === requested) || eligible[0];
  if (!initial) return;
  choosePaper(initial, id);
}

function hashTarget() {
  try { return decodeURIComponent(location.hash.slice(1)); }
  catch { return ''; }
}
function revealReference() {
  const target = $(hashTarget());
  if (target && reference?.contains(target) && !reference.open) {
    reference.open = true;
    target.scrollIntoView();
  }
}
window.addEventListener('hashchange', revealReference);
pick.addEventListener('change', () => { hint(); reset(); showBoundGuide(); });
$('cw-form').addEventListener('submit', (event) => { event.preventDefault(); run(); scrollToResult(); });
new MutationObserver(drawEdges).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });

if (CONSTS.length) {
  section.hidden = false;
  const id = hashTarget().startsWith('c-') ? hashTarget().slice(2) : '';
  chooseRow(row, paper || new URLSearchParams(location.search).get('paper'), id);
}
revealReference();
// For the tests: the values and the margins of the fixpoint, from the sources or with a value given by hand.
window.bzconstants = {
  values: (id, x) => { const st = id == null ? BASE : fixpoint({ id: id, x: x }), out = {}; for (const c of CONSTS) { const v = st.get(c.id); out[c.id] = v ? [v.num, v.status] : null; } return out; },
  margins: (id, x) => { const ms = id == null ? BASEM : margins(fixpoint({ id: id, x: x })), out = {}; CONDS.forEach((k, j) => { out[k.id] = ms[j] ? ms[j].value : null; }); return out; },
  apply: (id, text) => {
    if (!activePaper.constants.includes(id)) {
      const paper = paperFor(id);
      if (!paper) return '';
      choosePaper(paper, id);
    }
    pick.value = id;
    hint();
    reset();
    showBoundGuide();
    field.value = text;
    run();
    return said.textContent;
  },
  reset
};
return {chooseRow, reportImpact};
}
const dialog = $('cw-dialog');
const dock = $('cw-dock');
if (dock) {
  const opener = document.querySelector('[aria-controls="cw-dock"]');
  const impact = $('cw-proof-impact');
  let controller;
  function closeDock(restoreFocus) {
    if (dock.hidden) return;
    dock.hidden = true;
    opener.setAttribute('aria-expanded', 'false');
    document.dispatchEvent(new CustomEvent('bz-constant-impact', {detail: null}));
    if (restoreFocus) opener.focus({preventScroll: true});
  }
  opener.addEventListener('click', () => {
    if (!dock.hidden) { closeDock(false); return; }
    dock.hidden = false;
    opener.setAttribute('aria-expanded', 'true');
    document.dispatchEvent(new Event('bz-constant-open'));
    if (controller) controller.reportImpact();
    else controller = start(opener.dataset.cwRow, opener.dataset.cwPaper);
    $('cw-pick').focus({preventScroll: true});
  });
  $('cw-close').addEventListener('click', () => closeDock(true));
  document.addEventListener('bz-constant-close', () => closeDock(false));
  document.addEventListener('bz-constant-steps', (event) => {
    if (dock.hidden) return;
    const changed = event.detail.some(step => step.items.some(item => item.state !== 'input'));
    const status = $('cw-summary');
    if (!$('cw-value').hasAttribute('aria-invalid')) status.classList.toggle('cw-quiet-status', changed);
    impact.replaceChildren(element('h3', null, changed ? 'What changed' : 'In the proof'));
    if (!event.detail.length) {
      impact.append(element('p', null, 'No proof step is linked to this bound.'));
      return;
    }
    const list = element('ul');
    const dependents = element('ul');
    for (const step of event.detail) {
      const item = element('li', 'cw-impact-' + step.state);
      const button = element('button', null, step.title);
      button.type = 'button';
      button.dataset.proofStep = step.anchor;
      button.addEventListener('click', () =>
        document.dispatchEvent(new CustomEvent('bz-constant-proof-step', {detail: step.anchor})));
      item.append(button);
      const links = new Map();
      for (const entry of step.items) {
        if (entry.change || entry.state !== 'input') {
          const label = entry.state === 'input' ? 'Input' : entry.name;
          const change = element('div', 'cw-change');
          change.append(textElement('span', 'cw-change-label', label));
          if (entry.change) change.append(element('span', 'cw-change-value', entry.change));
          if (entry.state === 'failed') change.append(element('small', 'cw-check-failed', entry.label));
          item.append(change);
        }
        if (entry.passage) {
          const source = element('a', null, entry.context ? 'Paper context' : entry.passage[0]);
          source.href = entry.passage[1];
          links.set(entry.passage.join('\n'), source);
        }
      }
      if (links.size) {
        const references = element('div', 'cw-impact-sources');
        references.append(...links.values());
        item.append(references);
      }
      (step.items.length ? list : dependents).append(item);
    }
    impact.append(list);
    if (dependents.children.length) {
      const path = element('details', 'cw-more-steps');
      path.append(element('summary', null, 'Later proof steps'), dependents);
      impact.append(path);
    }
  });
  document.addEventListener('bz-constant-selection', (event) => {
    for (const button of impact.querySelectorAll('[data-proof-step]')) {
      if (button.dataset.proofStep === event.detail) button.setAttribute('aria-current', 'true');
      else button.removeAttribute('aria-current');
    }
  });
} else if (dialog) {
  let controller;
  for (const button of document.querySelectorAll('button[data-cw-row]')) {
    button.addEventListener('click', () => {
      const {cwRow, cwPaper} = button.dataset;
      dialog.showModal();
      if (controller) controller.chooseRow(cwRow, cwPaper);
      else controller = start(cwRow, cwPaper);
    });
  }
} else {
  start('');
}
})();
