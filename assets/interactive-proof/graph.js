/*
 * The proof graph of BlowupZoo: the viewer.
 *
 * One hand-written file, no framework and no build step; formulas are typeset by KaTeX
 * (vendor/katex). It draws the tree of a proof (written by the generator as data/<proof>.json
 * and wrapped as data/<proof>.js so that a page opened from a folder can load it): the main
 * theorem at the top, the steps of the proof in layers under it, with a line from a step to
 * each earlier step that it uses, then the parts of a step and the declarations that the proof
 * in words names, as lists that open in place. The Lean declarations behind them are shown in
 * the side panel.
 *
 * Contents: loading, text, the model, layout, drawing and motion, pan and zoom, selection and
 * the keyboard, the panel, search, the chips, the tour, the thought experiments, start.
 */
(function () {
'use strict';

/* --- loading ---------------------------------------------------------------------------------- */
var PG = window.PROOF_GRAPH = window.PROOF_GRAPH || {};
var reading = window.proofReading;
var explanations = window.proofComparisonExplanations;
var assets = new URL('.', document.currentScript.src);
function currentReading(n) {
  var stage = stageOf(n);
  return stage ? reading.steps[stage._no] : null;
}
function addHtml(parent, markup) {
  if (!markup) return;
  var content = el('template');
  content.innerHTML = markup;
  for (const link of content.content.querySelectorAll('a[href^="#"]')) {
    const hash = link.getAttribute('href');
    const step = /^#step-([0-9]+[a-z]?|[A-Z])$/.exec(hash);
    const target = step && N[0].c.map(node).find(function (n) { return n._no === step[1]; });
    link.setAttribute('href', 'notes.html' + hash);
    if (target) {
      link.addEventListener('click', function (event) {
        if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
        event.preventDefault();
        reveal(target._i);
      });
    }
  }
  parent.appendChild(content.content);
}
var store = {}, extras = {}, hooks = {};
PG.register = function (id, data) { store[id] = data; fire('data:' + id); };
PG.extra = function (id, kind, data) { (extras[id] = extras[id] || {})[kind] = data; fire(kind + ':' + id); };
function fire(key) { (hooks[key] || []).splice(0).forEach(function (f) { f(); }); }
function load(src, key, done, fail) {
  (hooks[key] = hooks[key] || []).push(done);
  var s = document.createElement('script');
  s.src = new URL(src, assets).href;
  s.onerror = function () { hooks[key] = []; if (fail) fail(); };
  document.head.appendChild(s);
}

/* --- small tools ------------------------------------------------------------------------------ */
function $(id) { return document.getElementById(id); }
function el(tag, cls, text) {
  var e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text != null) e.textContent = text;
  return e;
}
function clamp(x, a, b) { return x < a ? a : x > b ? b : x; }
function fmt(n) { return String(Math.round(n)).replace(/\B(?=(\d{3})+(?!\d))/g, ','); }
function plural(n, one, many) { return fmt(n) + ' ' + (n === 1 ? one : (many || one + 's')); }
function clear(e) { while (e.firstChild) e.removeChild(e.firstChild); return e; }

/* --- text: `code`, formulas in TeX between dollar signs (typeset by KaTeX), *emphasis* ------------- */
function tex(src, display) {
  var s = el('span');
  try { window.katex.render(src, s, { displayMode: !!display, throwOnError: true, strict: 'warn', output: 'html' }); }
  catch (err) { console.error('KaTeX cannot typeset "' + src + '": ' + err.message); s.textContent = src; }
  return s;
}
function rich(text, into) {
  /* a displayed formula, a formula, code, emphasis (which may hold code: *Lemma 3.2 for `A`.*) */
  var re = /\$\$([\s\S]+?)\$\$|\$([^$]+)\$|`([^`]*)`|\*((?:`[^`]*`|[^*\s`])(?:`[^`]*`|[^*`])*?)\*(?![A-Za-z0-9])/g, last = 0, m;
  text = String(text == null ? '' : text);
  while ((m = re.exec(text))) {
    if (m.index > last) into.appendChild(document.createTextNode(text.slice(last, m.index)));
    if (m[1] != null) into.appendChild(tex(m[1], true));
    else if (m[2] != null) into.appendChild(tex(m[2], false));
    else if (m[3] != null) into.appendChild(el('code', null, m[3]));
    else into.appendChild(rich(m[4], el('em')));
    last = re.lastIndex;
  }
  if (last < text.length) into.appendChild(document.createTextNode(text.slice(last)));
  return into;
}
/* a text without its marks, for a tooltip, the title of the page and the search: the common letters of
   TeX become the letters themselves */
var LETTERS = { alpha: 'α', beta: 'β', gamma: 'γ', delta: 'δ', varepsilon: 'ε', epsilon: 'ε', zeta: 'ζ', eta: 'η', theta: 'θ',
  kappa: 'κ', lambda: 'λ', mu: 'μ', nu: 'ν', xi: 'ξ', pi: 'π', rho: 'ρ', sigma: 'σ', tau: 'τ', varphi: 'φ', phi: 'φ', chi: 'χ',
  psi: 'ψ', omega: 'ω', Delta: 'Δ', Pi: 'Π', Sigma: 'Σ', Omega: 'Ω', Lambda: 'Λ', nabla: '∇', partial: '∂', infty: '∞',
  times: '×', cdot: '·', le: '≤', ge: '≥', ne: '≠', to: '→', uparrow: '↑', 'in': '∈', ell: 'ℓ', sqrt: '√' };
function plain(text) {
  return String(text == null ? '' : text)
    .replace(/\\(?:mathbb|mathcal|mathrm|operatorname|text)\s*\{([^{}]*)\}/g, '$1')
    .replace(/\\([A-Za-z]+)\s?/g, function (all, name) { return LETTERS[name] || name; })
    .replace(/[`$*{}]/g, '').replace(/\s+/g, ' ');
}
/* --- the model -------------------------------------------------------------------------------- */
var D = null, N = [];                            // the data and its nodes
/* the state: `sel` is the box that is marked, `pan` the node that the panel shows (a declaration behind a box
   has no box of its own); `links` are the links between the steps, `up` and `down` the drawn ones by step */
var S = { id: '', sel: -1, pan: -1, view: { x: 0, y: 0, k: 1 }, shown: [], mode: null, exp: null, route: 'paper', allOpen: false, tour: -1, links: [], fig: [], up: {}, down: {} };
var routeOpened = new Set();
var constantMatches = null, constantSteps = new Map(), constantLinks = new Set();
var dom = {}, byName = {}, byKey = {}, users = null;
var W = { root: 344, stage: 232, list: 306 }, GAPX = 46, GAPY = 46, VGAP = 7, INDENT = 24, PAD = 26, FRAME = 9;
var KIND = { root: 'The theorem', stage: 'Step', step: 'Part of a step', comparison: 'Documented difference', claim: 'Claim', decl: 'Lean declaration',
  ext: 'Lean declaration', pool: 'Lean declarations', folder: 'Lean folder', file: 'Lean file', original: 'Earlier Lean proof',
  odecl: 'Declaration of the earlier Lean proof' };
var KEYWORD = { theorem: 'Lean theorem', lemma: 'Lean theorem', def: 'Lean definition', abbrev: 'Lean definition',
  structure: 'Lean structure', 'class': 'Lean class', instance: 'Lean instance', inductive: 'Lean inductive type',
  opaque: 'Lean constant' };
function node(i) { return N[i]; }

function prepare(data) {
  D = data; N = data.nodes;
  byName = {}; byKey = { root: N[0] };
  var i, n, up, letters = 0;
  for (i = 0; i < N.length; i++) {
    n = N[i]; up = n.p >= 0 ? N[n.p] : null;
    n._i = i; n._d = up ? up._d + 1 : 0; n._open = false; n.c = n.c || [];
    var own = 0, g = n.g || [];
    for (var t = 0; t < g.length; t++) own |= 1 << g[t];
    /* a tag marks the box that carries it and no other: nothing is passed down */
    n._own = own; n._sub = 0; n._rsub = 0;
    n._rt = n.rt || (up && up._rti ? up._rt : 0);
    n._rti = n.rt ? (n.ri ? 1 : 0) : (up && up._rti ? 1 : 0);
    /* a declaration by its name, and by its name and file where two files declare the name */
    if (n.nm && (n.k === 'decl' || n.k === 'ext')) { if (!byName[n.nm]) byName[n.nm] = n; if (n.f != null) byKey[n.nm + '@' + D.files[n.f]] = n; }
    if (n.k === 'stage' && n.sec) byKey[n.sec] = n;
    /* a part by the heading of the proof outline as it is written, and without the marks of its formulas */
    if (n.k === 'step' && up && up.sec) { byKey[up.sec + '#' + n.t] = n; byKey[up.sec + '#' + plain(n.t)] = n; }
    /* the number of a node: the step (a letter for the shared background), then its place under each node above
       it, the boxes first, so that the numbers of the boxes have no gap, then what has no box */
    if (!up) n._no = '';
    else if (n.k === 'stage') n._no = n.num != null ? String(n.num) : String.fromCharCode(65 + letters++);
    else {
      if (!up._place) {
        var place = up._place = {}, k = 0;
        up.c.forEach(function (j) { if (isBox(N[j])) place[j] = ++k; });
        up.c.forEach(function (j) { if (!place[j]) place[j] = ++k; });
      }
      n._no = up._no + '.' + up._place[i];
    }
  }
  N.slice().forEach(function (step) {
    if (step.k !== 'stage') return;
    var record = currentReading(step);
    step.comparisons = (record ? record.rows : []).map(function (row) {
      var details = explanations[S.id][row.title] || {};
      var branch = { k: 'comparison', t: details.label || row.title, comparison: row, details: details, c: [], p: step._i,
        _i: N.length, _d: 2, _open: false,
        _own: 0, _sub: 0, _rsub: 0 };
      var key = 'comparison:' + row.title;
      if (!byKey[key]) byKey[key] = branch;
      N.push(branch);
      return branch;
    });
    step.hasChanges = step.comparisons.some(function (branch) { return !branch.details.bridge; });
  });
  for (i = N.length - 1; i > 0; i--) {
    n = N[i]; up = N[n.p];
    up._sub |= n._sub | n._own;
    up._rsub |= n._rsub | (n._rt ? 1 << n._rt : 0);
  }
  users = null; index = null;
  /* the links between the steps: the drawn ones give each step the steps above it and below it. Data
     without links: every step hangs under the theorem */
  S.up = {}; S.down = {};
  S.links = (D.links || N[0].c.map(function (i) { return { a: 0, b: i, v: [], d: 1, plain: 1 }; })).filter(function (L) { return L.d; });
  S.links.forEach(function (L) { (S.up[L.b] = S.up[L.b] || []).push(L.a); (S.down[L.a] = S.down[L.a] || []).push(L.b); });
  S.fig = (D.figure || []).map(function (F) { F.fig = 1; return F; });

}
function usersOf(i) {
  if (!users) {
    users = {};
    for (var a = 0; a < N.length; a++) {
      var u = N[a].u;
      if (u) for (var b = 0; b < u.length; b++) (users[u[b]] = users[u[b]] || []).push(a);
    }
  }
  /* the declarations of an original route are not users of the default route, and the reverse */
  var mine = N[i].k === 'odecl' || N[i].k === 'original';
  return (users[i] || []).filter(function (a) { return (N[a].k === 'odecl' || N[a].k === 'original') === mine; });
}
function extData() { return (extras[S.id] || {}).ext; }
/* The boxes of the graph are the theorem, its steps, the parts of a step and the declarations that the proof in
   words names for a part (a claim holds several of them). What Lean adds is in the side panel, as lists: the
   part "In Lean" of a step, its supporting declarations, and every declaration behind a named one. */
function isBox(n) {
  if (n.k === 'root' || n.k === 'stage' || n.k === 'comparison') return true;
  var up = N[n.p];
  if (n.k === 'step') return !n.lean && up.k === 'stage';
  if (n.k === 'claim' || n.k === 'decl' || n.k === 'ext' || n.k === 'original') return up.k === 'stage' || (up.k === 'step' && !up.lean);
  return false;
}
function boxAbove(n) { while (!isBox(n)) n = N[n.p]; return n; }
function kids(n) {
  if (n.k === 'stage' && (S.route === 'paper' || routeOpened.has(n))) return n.comparisons;
  if (n._kids) return n._kids;
  var out = n.k === 'stage' ? n.comparisons.slice() : [];
  if (isBox(n)) for (var a = 0; a < n.c.length; a++) if (isBox(N[n.c[a]])) out.push(N[n.c[a]]);
  return (n._kids = out);
}
function canOpen(n) { return kids(n).length > 0; }
/* the number as it is shown: whole for six levels, the two ends of a longer one (the step and its part, then
   the last two places); a step ends with a point */
function numberOf(n) {
  var no = n._no;
  if (no == null || no === '') return '';
  var parts = no.split('.');
  if (parts.length > 6) no = parts.slice(0, 2).join('.') + '…' + parts.slice(-2).join('.');
  return n.k === 'stage' ? no + '.' : no;
}
/* the number as an element; a shortened number shows the whole one on hover */
function numberEl(n, before) {
  var no = numberOf(n);
  if (!no) return null;
  var e = el('span', 'no', (before || '') + no);
  if (no.indexOf('…') >= 0) e.title = n._no;
  return e;
}
function named(n) { var no = numberOf(n); return (no ? no + ' ' : '') + titleOf(n); }
function titleOf(n) {
  return n.k === 'original' ? n.t.replace(/^Original route:/, 'Earlier Lean proof:') : n.t;
}
function methodOf(n) {
  var labels = n.k === 'stage' && reading.labels[n._no];
  return labels ? labels[S.route === 'paper' ? 0 : 1] : '';
}
/* under the title of a box: the library of a declaration that is not the repository's own, and nothing else */
function badgeOf(n) { return (n.k === 'decl' || n.k === 'ext') && n.lib ? n.lib : ''; }

/* --- layout -------------------------------------------------------------------------------------
   The theorem is at the top. Its steps stand in layers under it, by the links between them: a step is below
   every step from which a link leads to it (the layer is in the data, with the rule of the directions), and the
   steps of a layer keep the order of the proof.
   What a box holds hangs under it as an indented list, and an open step is drawn with a frame around its list. */
function narrow() { return window.innerWidth <= 760; }    // a phone: the same width as in the style sheet
function nodeW(n) {
  if (n._d === 0) return narrow() ? 300 : W.root;
  if (n._d === 1) return narrow() ? 164 : W.stage;
  return narrow() ? 272 : W.list;
}
function size(n) {
  var ks = n._open ? kids(n) : [], a;
  if (n._d === 0) { for (a = 0; a < ks.length; a++) size(ks[a]); layers(n, ks); return; }
  n._sw = n._w; n._sh = n._h;
  for (a = 0; a < ks.length; a++) {
    size(ks[a]);
    n._sw = Math.max(n._sw, INDENT + ks[a]._sw);
    n._sh += VGAP + ks[a]._sh;
  }
}
/* the places of the steps: the layers from the bottom up, each box as near as the order of its layer allows to
   the middle of the boxes below that it uses, so that the theorem stands over the middle of the whole */
function layers(root, ks) {
  var rows = [], a, b, k;
  for (a = 0; a < ks.length; a++) { k = ks[a]; (rows[(k.ly || 1) - 1] = rows[(k.ly || 1) - 1] || []).push(k); }
  rows = rows.filter(Boolean);
  var y = root._h + GAPY, mid = {}, x0 = Infinity, x1 = -Infinity;
  function over(n) {                           // the middle of the placed boxes that a box is linked to below it
    var downs = (S.down[n._i] || []).filter(function (d) { return mid[d] != null; }), sum = 0;
    for (var c = 0; c < downs.length; c++) sum += mid[downs[c]];
    return downs.length ? sum / downs.length : null;
  }
  for (a = 0; a < rows.length; a++) {
    var h = 0;
    for (b = 0; b < rows[a].length; b++) { k = rows[a][b]; k._ly = y; if (k._sh > h) h = k._sh; }
    y += h + GAPY;
  }
  for (a = rows.length - 1; a >= 0; a--) {
    /* a link that passes this layer on its way down needs room between two boxes */
    var layer = a + 1, pass = S.links.filter(function (L) { return (N[L.a].ly || 0) < layer && (N[L.b].ly || 1) > layer; }).length;
    var row = rows[a], x = -Infinity, pushed = 0, gap = (narrow() ? 18 : GAPX) + (pass ? 18 + 12 * pass : 0);
    for (b = 0; b < row.length; b++) {
      k = row[b];
      var want = over(k);
      want = want != null ? want - k._w / 2 : (b ? x : -k._w / 2);
      k._lx = Math.max(want, x);
      pushed += k._lx - want;
      x = k._lx + k._sw + gap;
    }
    for (b = 0; b < row.length; b++) {                 // the row as a whole gives back the mean of what the order pushed
      k = row[b];
      k._lx -= pushed / row.length; mid[k._i] = k._lx + k._w / 2;
      if (k._lx < x0) x0 = k._lx;
      if (k._lx + k._sw > x1) x1 = k._lx + k._sw;
    }
  }
  var top = over(root);
  root._lx = (top != null ? top : rows.length ? (x0 + x1) / 2 : 0) - root._w / 2;
  x0 = Math.min(x0, root._lx); x1 = Math.max(x1, root._lx + root._w);
  root._rows = rows; root._x0 = x0; root._sw = x1 - x0; root._sh = y - GAPY;
}
function place(n, x, y) {
  var ks = n._open ? kids(n) : [], a;
  n._x = x; n._y = y;
  if (n._d === 0) {
    n._x = n._lx - n._x0;
    for (a = 0; a < ks.length; a++) place(ks[a], ks[a]._lx - n._x0, ks[a]._ly);
    return;
  }
  var cy = y + n._h + VGAP;
  for (a = 0; a < ks.length; a++) { place(ks[a], x + INDENT, cy); cy += ks[a]._sh + VGAP; }
}
function visible() {
  var out = [];
  (function walk(n) { out.push(n); if (n._open) { var ks = kids(n); for (var a = 0; a < ks.length; a++) walk(ks[a]); } })(N[0]);
  return out;
}
function elFor(n) {
  if (n._el) return n._el;
  var e = el('div', 'node k-' + n.k);
  e.id = 'n' + n._i; e._n = n;
  e.setAttribute('role', 'treeitem');
  e.setAttribute('aria-level', n._d + 1);
  var title = el('span', 't'), no = numberEl(n);
  if (no) title.appendChild(no);
  e.appendChild(rich(titleOf(n), title));
  var badge = methodOf(n) || badgeOf(n);
  if (badge) e.appendChild(el('span', 'b', badge));
  if (n.k === 'comparison' && n.details.bridge) e.classList.add('statement-bridge');
  if (n.k === 'stage') {
    if (n.hasChanges) {
      e.classList.add('changed-route', 'rin');
      e.appendChild(el('span', 'mk', '◆')).title = 'This stage has a documented difference';
    }
  }
  else if (n._rt === 1) { e.classList.add('rt1'); e.appendChild(el('span', 'mk', '◆')).title = computedOnly(n) ? 'Differs from the original route' : 'Another route than the paper'; }
  else if (n._rt === 2) { e.classList.add('rt2'); e.appendChild(el('span', 'mk', '◇')).title = 'Original route, kept in the library'; }
  if (n.bg) e.classList.add('bg');
  n._el = e;
  return e;
}
function stateOf(n) {
  var e = n._el, c = e.classList, expandable = canOpen(n);
  c.toggle('can', expandable);
  c.toggle('open', expandable && !!n._open);
  if (expandable) e.setAttribute('aria-expanded', String(!!n._open));
  else e.removeAttribute('aria-expanded');
  c.toggle('sel', S.sel === n._i);
  e.setAttribute('aria-selected', S.sel === n._i ? 'true' : 'false');
  var m = S.mode, h1 = false, h2 = false;
  if (m && m.type === 'tag') { h1 = !!(n._own & (1 << m.i)); h2 = !h1 && !!(n._sub & (1 << m.i)); }
  else if (m && m.type === 'route') { h1 = n._rt === m.r; h2 = !h1 && (!!(n._rsub & (1 << m.r)) || (m.r === 1 && n.k === 'stage' && !!n.dr)); }
  c.toggle('h1', h1); c.toggle('h2', h2);
  paintConstant(n);
}

/* --- drawing and motion --------------------------------------------------------------------------- */
var A = null, raf = 0;
function layout(viewFor) {
  var vis = visible(), a, n;
  for (a = 0; a < vis.length; a++) {
    n = vis[a];
    var e = elFor(n), w = nodeW(n);
    if (n._w !== w) { e.style.width = w + 'px'; n._w = w; n._h = 0; }
    if (!e.parentNode) { e.style.opacity = '0'; dom.world.appendChild(e); n._cx = null; }
    stateOf(n);
  }
  for (a = 0; a < vis.length; a++) { n = vis[a]; if (!n._h) n._h = n._el.offsetHeight; }
  size(N[0]); place(N[0], 0, 0);
  var now = {};
  for (a = 0; a < vis.length; a++) now[vis[a]._i] = 1;
  var gone = S.shown.filter(function (m) { return !now[m._i]; });
  /* boxes that an earlier layout sent away and that are still on their way go on */
  if (A) A.gone.forEach(function (m) { if (!now[m._i] && m._el && m._el.parentNode && gone.indexOf(m) < 0) gone.push(m); });
  S.shown = vis;
  if (S.exp) paintExperiment(false);
  var quick = vis.length + gone.length > 1500 || window.matchMedia('(prefers-reduced-motion: reduce)').matches;
  for (a = 0; a < vis.length; a++) {
    n = vis[a];
    if (n._cx == null) {
      var p = n.p >= 0 ? node(n.p) : null;
      n._cx = p && p._cx != null ? p._cx : n._x; n._cy = p && p._cx != null ? p._cy : n._y; n._co = 0;
    }
    n._fx = n._cx; n._fy = n._cy; n._fo = n._co;
  }
  for (a = 0; a < gone.length; a++) {
    n = gone[a];
    var up = node(n.p);
    while (!now[up._i] && up.p >= 0) up = node(up.p);
    n._fx = n._cx; n._fy = n._cy; n._fo = n._co; n._gx = up._x; n._gy = up._y;
  }
  /* a layout without a view of its own (a face arrived, more boxes were asked for) must not stop a view
     that is on its way: the same view is computed again for the new places */
  var kept = !viewFor && A && A.to && !A.viewFor ? A.to : null;       // a view on its way to a fixed place goes on
  if (!viewFor && A && A.to && A.viewFor) viewFor = A.viewFor;
  var to = viewFor ? viewFor() : kept;
  A = { t0: performance.now(), dur: quick ? 0 : 320, vis: vis, gone: gone, from: to ? { x: S.view.x, y: S.view.y, k: S.view.k } : null, to: to, viewFor: viewFor };
  cancelAnimationFrame(raf);
  raf = requestAnimationFrame(frame);
}
function viewTo(to, dur) {
  if (!to) return;
  var vis = S.shown;
  var gone = A ? A.gone : [];                    // boxes on their way out go on from where they are
  vis.concat(gone).forEach(function (n) { n._fx = n._cx; n._fy = n._cy; n._fo = n._co; });
  A = { t0: performance.now(), dur: dur == null ? 320 : dur, vis: vis, gone: gone, from: { x: S.view.x, y: S.view.y, k: S.view.k }, to: to };
  cancelAnimationFrame(raf);
  raf = requestAnimationFrame(frame);
}
function frame(now) {
  var a = A;
  if (!a) return;
  var t = a.dur ? Math.min(1, (now - a.t0) / a.dur) : 1, e = 1 - Math.pow(1 - t, 3), b, n;
  for (b = 0; b < a.vis.length; b++) {
    n = a.vis[b];
    n._cx = n._fx + (n._x - n._fx) * e; n._cy = n._fy + (n._y - n._fy) * e; n._co = n._fo + (1 - n._fo) * e;
    put(n);
  }
  for (b = 0; b < a.gone.length; b++) {
    n = a.gone[b];
    n._cx = n._fx + (n._gx - n._fx) * e; n._cy = n._fy + (n._gy - n._fy) * e; n._co = n._fo * (1 - e);
    put(n);
  }
  if (a.to) {
    S.view.x = a.from.x + (a.to.x - a.from.x) * e; S.view.y = a.from.y + (a.to.y - a.from.y) * e;
    S.view.k = a.from.k + (a.to.k - a.from.k) * e;
    applyView();
  }
  edges(a.vis);
  if (t < 1) { raf = requestAnimationFrame(frame); return; }
  for (b = 0; b < a.gone.length; b++) {
    n = a.gone[b];
    if (n._el && n._el.parentNode) n._el.parentNode.removeChild(n._el);
    n._cx = null;
  }
  A = null;
}
function put(n) {
  var s = n._el.style;
  s.transform = 'translate(' + n._cx.toFixed(1) + 'px,' + n._cy.toFixed(1) + 'px)';
  s.opacity = n._co > 0.995 ? '' : n._co.toFixed(3);
}
/* the lines: the stem of each open list, the frame of an open step, and the links between the steps */
function edges(vis) {
  var d = '', f = '', a, b, n, ks, c;
  for (a = 0; a < vis.length; a++) {
    n = vis[a];
    if (!n._open || n._d === 0) continue;
    ks = kids(n);
    if (!ks.length) continue;
    var sx = n._cx + 11, sy = n._cy + n._h, last = ks[ks.length - 1];
    d += 'M' + sx.toFixed(1) + ' ' + sy.toFixed(1) + 'V' + (last._cy + Math.min(last._h / 2, 18)).toFixed(1);
    for (b = 0; b < ks.length; b++) {
      c = ks[b];
      d += 'M' + sx.toFixed(1) + ' ' + (c._cy + Math.min(c._h / 2, 18)).toFixed(1) + 'H' + c._cx.toFixed(1);
    }
    if (n._d === 1) {
      f += 'M' + (n._cx - FRAME).toFixed(1) + ' ' + (n._cy - FRAME).toFixed(1) + 'h' + (n._sw + 2 * FRAME).toFixed(1) +
        'v' + (n._sh + 2 * FRAME).toFixed(1) + 'h' + (-n._sw - 2 * FRAME).toFixed(1) + 'z';
    }
  }
  dom.path.setAttribute('d', d);
  dom.frames.setAttribute('d', f);
  drawLinks();
}
function framed(n) { return n._d === 1 && n._open && kids(n).length > 0; }
function lowEdge(n) { return framed(n) ? n._cy + n._sh + FRAME : n._cy + n._h; }
function bend(x1, y1, x2, y2) {
  var m = (y2 - y1) / 2;
  return 'C' + x1.toFixed(1) + ' ' + (y1 + m).toFixed(1) + ' ' + x2.toFixed(1) + ' ' + (y2 - m).toFixed(1) + ' ' + x2.toFixed(1) + ' ' + y2.toFixed(1);
}
/* The lines between the steps. A link (S.links) runs from the lower edge of the step that uses to the upper edge
   of the step that is used; where it passes a layer between the two, it goes down in the free space nearest to
   the straight line. An arrow of the figure of the proof outline that the named declarations do not have (S.fig)
   is drawn dotted between its two boxes, wherever they stand. */
function drawLinks() {
  var rows = N[0]._rows || [], taken = {};
  function lowOf(row) { var low = -Infinity; row.forEach(function (k) { if (k._cx != null && lowEdge(k) > low) low = lowEdge(k); }); return low; }
  function down(u, v) {                        // from the upper box u to the lower box v
    var x = u._cx + u._w / 2, y = lowEdge(u), x2 = v._cx + v._w / 2, y2 = v._cy - (framed(v) ? FRAME : 0), b;
    var d = 'M' + x.toFixed(1) + ' ' + y.toFixed(1);
    /* straight down under its own box to the lower edge of its layer, where a step beside it may be open */
    if (u.ly && rows[u.ly - 1] && lowOf(rows[u.ly - 1]) > y + 1) { y = lowOf(rows[u.ly - 1]); d += 'V' + y.toFixed(1); }
    for (var r = (u.ly || 0); r < (v.ly || 1) - 1 && r < rows.length; r++) {
      var row = rows[r], top = Infinity, low = -Infinity, spans = [];
      for (b = 0; b < row.length; b++) {
        var k = row[b];
        if (k._cx == null) continue;
        if (k._cy < top) top = k._cy;
        if (lowEdge(k) > low) low = lowEdge(k);
        spans.push([k._cx - FRAME - 7, k._cx + (framed(k) ? k._sw : k._w) + FRAME + 7]);
      }
      if (!spans.length) continue;
      top -= FRAME + 3; low += 3;
      var line = x + (x2 - x) * ((top + low) / 2 - y) / (y2 - y), way = line, best = Infinity;
      if (spans.some(function (s) { return line > s[0] && line < s[1]; })) {
        var free = [spans[0][0] - 12, spans[spans.length - 1][1] + 12];
        for (b = 1; b < spans.length; b++) free.push((spans[b - 1][1] + spans[b][0]) / 2);
        free.forEach(function (t) { if (Math.abs(t - line) < best) { best = Math.abs(t - line); way = t; } });
        var key = r + ':' + Math.round(way);          // two links in one space run side by side
        way += 11 * (taken[key] || 0);
        taken[key] = (taken[key] || 0) + 1;
      }
      d += bend(x, y, way, top) + 'V' + low.toFixed(1);
      x = way; y = low;
    }
    return d + bend(x, y, x2, y2);
  }
  function beside(u, v, row) {                 // two boxes of one layer: straight across, or over a box between them
    var l = u._cx < v._cx ? u : v, r = l === u ? v : u;
    if (!row.some(function (k) { return k !== l && k !== r && k._cx != null && k._cx > l._cx && k._cx < r._cx; })) {
      var y = Math.max(l._cy, r._cy) + 22;
      return 'M' + (l._cx + l._w).toFixed(1) + ' ' + y.toFixed(1) + 'H' + r._cx.toFixed(1);
    }
    var x1 = l._cx + l._w - 30, x2 = r._cx + 30, y1 = l._cy - (framed(l) ? FRAME : 0), y2 = r._cy - (framed(r) ? FRAME : 0), up = Math.min(y1, y2) - 30;
    return 'M' + x1.toFixed(1) + ' ' + y1.toFixed(1) + 'C' + x1.toFixed(1) + ' ' + up.toFixed(1) + ' ' + x2.toFixed(1) + ' ' + up.toFixed(1) + ' ' + x2.toFixed(1) + ' ' + y2.toFixed(1);
  }
  S.links.concat(S.fig).forEach(function (L) {
    var u = N[L.a], v = N[L.b];
    if (!L.el) return;
    if (!N[0]._open || u._cx == null || v._cx == null || !u._el || !v._el || !u._el.parentNode || !v._el.parentNode) { L.el.style.display = 'none'; return; }
    L.el.style.display = '';
    var lu = u.ly || 0, lv = v.ly || 0, d = lu === lv ? beside(u, v, rows[lu - 1] || []) : lu < lv ? down(u, v) : down(v, u);
    L.line.setAttribute('d', d); L.hit.setAttribute('d', d);

  });
}
/* what a line says, for the label under the pointer: who uses whom, and nothing else. What counts as a use, which
   way a line runs and why a line is dotted (an arrow of the figure of the proof outline that the named
   declarations do not show) is said in the generator, Builder.step_graph. */
function stepName(s) { return s.k === 'root' ? 'the theorem' : s.bg ? 'the background ' + s._no : 'step ' + s._no; }
function linkText(L) {
  var u = N[L.a], v = N[L.b];
  if (!L.fig && !L.plain && !L.v.length) return '';
  return stepName(u).charAt(0).toUpperCase() + stepName(u).slice(1) + ' uses ' + stepName(v) + (L.fig ? ' (in the proof outline).' : '.');
}
function makeLinks() {
  var ns = 'http://www.w3.org/2000/svg', G = clear(dom.links);
  S.links.concat(S.fig).forEach(function (L) {
    var text = linkText(L);
    L.el = G.appendChild(document.createElementNS(ns, 'g'));
    L.line = L.el.appendChild(document.createElementNS(ns, 'path'));
    L.line.setAttribute('class', 'link' + (L.fig ? ' fig' : ''));
    L.hit = L.el.appendChild(document.createElementNS(ns, 'path'));
    L.hit.setAttribute('class', 'hit');
    if (!text) return;
    L.hit.appendChild(document.createElementNS(ns, 'title')).textContent = text;
    L.hit.addEventListener('pointerenter', function (ev) { L.el.classList.add('over'); tip(text, ev); });
    L.hit.addEventListener('pointermove', function (ev) { tip(null, ev); });
    L.hit.addEventListener('pointerleave', function () { L.el.classList.remove('over'); tip(''); });
  });
}
/* the lines of the marked step are drawn stronger */
function markLinks() {
  S.links.concat(S.fig).forEach(function (L) {
    if (!L.el) return;
    L.el.classList.toggle('on', !constantSteps.size && S.sel > 0 && (L.a === S.sel || L.b === S.sel));
    L.el.classList.toggle('cw-link', constantLinks.has(L));
  });
}
/* the label under the pointer: tip(text, event) shows it, tip(null, event) moves it, tip('') hides it */
function tip(text, ev) {
  var t = dom.tip;
  if (text === '') { t.hidden = true; return; }
  if (text != null) { t.textContent = text; t.hidden = false; }
  var r = dom.view.getBoundingClientRect(), x = ev.clientX - r.left + 14, y = ev.clientY - r.top + 16;
  t.style.left = Math.min(x, r.width - t.offsetWidth - 8) + 'px';
  t.style.top = Math.min(y, r.height - t.offsetHeight - 8) + 'px';
}
function applyView() {
  var v = S.view;
  dom.world.style.transform = 'translate(' + v.x.toFixed(2) + 'px,' + v.y.toFixed(2) + 'px) scale(' + v.k.toFixed(4) + ')';
}
/* the view that shows a set of boxes: `zoom` lets it come closer, up to scale 1 */
function boxOf(nodes) {
  var x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (var a = 0; a < nodes.length; a++) {
    var n = nodes[a];
    if (n._x < x0) x0 = n._x;
    if (n._y < y0) y0 = n._y;
    if (n._x + n._w > x1) x1 = n._x + n._w;
    if (n._y + n._h > y1) y1 = n._y + n._h;
  }
  return { x: x0, y: y0, w: x1 - x0, h: y1 - y0 };
}
/* `zoom` is 'all' for everything that is open (any size), true for a step with its parts (a size
   that reads, between 0.72 and 1), false for a list, which keeps the size unless it does not read */
function viewOf(nodes, zoom, first) {
  var b = boxOf(nodes), cw = dom.view.clientWidth, ch = dom.view.clientHeight, k = S.view.k;
  var fit = Math.min((cw - 2 * PAD) / b.w, (ch - 2 * PAD) / b.h);
  if (zoom === 'all') k = clamp(fit, 0.02, 1);
  else if (zoom) k = clamp(fit, 0.72, 1);
  else if (k < 0.8 || k > 1.7) k = clamp(fit, 0.86, 1);
  var x = S.view.x, y = S.view.y, wide = b.w * k > cw - 2 * PAD, tall = b.h * k > ch - 2 * PAD;
  if (zoom || k !== S.view.k) {
    x = wide && first ? cw / 2 - (first._x + first._w / 2) * k : (cw - b.w * k) / 2 - b.x * k;
    y = (tall ? (first && first._y > b.y ? 70 : PAD) : clamp((ch - b.h * k) * 0.3, PAD, 150)) - (tall && first ? first._y : b.y) * k;
  } else {
    var left = b.x * k + x, top = b.y * k + y;
    if (b.w * k > cw - 2 * PAD) x += PAD - left;
    else if (left < PAD) x += PAD - left;
    else if (left + b.w * k > cw - PAD) x -= left + b.w * k - (cw - PAD);
    if (b.h * k > ch - 2 * PAD) y += PAD - top;
    else if (top < PAD) y += PAD - top;
    else if (top + b.h * k > ch - PAD) y -= top + b.h * k - (ch - PAD);
  }
  if (first) {                                   // the first box must be on the screen whatever else is
    var fx = first._x * k + x, fy = first._y * k + y;
    if (fx < PAD) x += PAD - fx; else if (fx + first._w * k > cw - PAD) x -= fx + first._w * k - (cw - PAD);
    if (fy < PAD) y += PAD - fy; else if (fy + first._h * k > ch - PAD) y -= fy + first._h * k - (ch - PAD);
  }
  return { x: x, y: y, k: k };
}
function around(n, zoom) {
  var set = [n];
  if (n._open) set = set.concat(kids(n));
  return function () { return viewOf(set, zoom, n); };
}
function fitAll() { return viewOf(S.shown, 'all', null); }
function expandedView(anchor) {
  var overview = fitAll();
  if (overview.k >= 0.88) return overview;
  var k = 0.88;
  var x = dom.view.clientWidth / 2 - (anchor._x + anchor._w / 2) * k;
  var y = (anchor.k === 'root' ? PAD : dom.view.clientHeight / 4) - anchor._y * k;
  return { x: x, y: y, k: k };
}
/* the first view: everything, unless that would be too small to read; then the top of the graph at a size that reads */
function home() { return viewOf(S.shown, true, N[0]); }
/* for the tests and for the curious: the state of the viewer */
PG.inspect = function () { return { S: S, D: D, N: N, kids: kids, canOpen: canOpen, reveal: reveal }; };

/* --- pan and zoom --------------------------------------------------------------------------------- */
var ptrs = {}, drag = null, pinch = null;
function local(ev) { var r = dom.view.getBoundingClientRect(); return { x: ev.clientX - r.left, y: ev.clientY - r.top }; }
function stopView() { if (A && A.to) { A.to = null; } }
function zoomAt(x, y, factor) {
  stopView();
  var v = S.view, k = clamp(v.k * factor, 0.02, 2.4);
  v.x = x - (x - v.x) * (k / v.k); v.y = y - (y - v.y) * (k / v.k); v.k = k;
  applyView();
}
function onDown(ev) {
  if (ev.target.closest('.tour')) return;
  if (ev.pointerType === 'mouse' && ev.button !== 0) return;
  var p = local(ev);
  ptrs[ev.pointerId] = p;
  var ids = Object.keys(ptrs);
  if (ids.length === 1) {
    drag = { id: ev.pointerId, x0: p.x, y0: p.y, vx: S.view.x, vy: S.view.y, moved: false, target: ev.target };
    pinch = null;
  } else if (ids.length === 2) {
    var a = ptrs[ids[0]], b = ptrs[ids[1]];
    pinch = { d: Math.hypot(a.x - b.x, a.y - b.y) || 1, mx: (a.x + b.x) / 2, my: (a.y + b.y) / 2, x: S.view.x, y: S.view.y, k: S.view.k };
    if (drag) drag.moved = true;
  }
  try { dom.view.setPointerCapture(ev.pointerId); } catch (e) { /* a pointer that cannot be captured */ }
}
function onMove(ev) {
  if (!ptrs[ev.pointerId]) return;
  var p = local(ev);
  ptrs[ev.pointerId] = p;
  var ids = Object.keys(ptrs);
  if (pinch && ids.length >= 2) {
    var a = ptrs[ids[0]], b = ptrs[ids[1]], d = Math.hypot(a.x - b.x, a.y - b.y) || 1;
    var mx = (a.x + b.x) / 2, my = (a.y + b.y) / 2, k = clamp(pinch.k * d / pinch.d, 0.1, 2.4);
    stopView();
    S.view.k = k;
    S.view.x = mx - (pinch.mx - pinch.x) * (k / pinch.k);
    S.view.y = my - (pinch.my - pinch.y) * (k / pinch.k);
    applyView();
  } else if (drag && drag.id === ev.pointerId) {
    var dx = p.x - drag.x0, dy = p.y - drag.y0;
    if (!drag.moved && Math.abs(dx) + Math.abs(dy) > 5) { drag.moved = true; dom.view.classList.add('drag'); }
    if (drag.moved) { stopView(); S.view.x = drag.vx + dx; S.view.y = drag.vy + dy; applyView(); }
  }
}
function onUp(ev) {
  if (!ptrs[ev.pointerId]) return;
  delete ptrs[ev.pointerId];
  var left = Object.keys(ptrs).length;
  if (left < 2) pinch = null;
  if (drag && drag.id === ev.pointerId) {
    var d = drag;
    drag = null;
    dom.view.classList.remove('drag');
    if (!d.moved && ev.type === 'pointerup') {
      var box = d.target.closest ? d.target.closest('.node') : null;
      dom.view.focus({ preventScroll: true });
      if (box && box._n) activate(box._n);
    }
  }
  if (left === 1 && !drag) {                   // one finger stays after a pinch: go on moving from here
    var id = Object.keys(ptrs)[0];
    drag = { id: +id, x0: ptrs[id].x, y0: ptrs[id].y, vx: S.view.x, vy: S.view.y, moved: true, target: dom.view };
  }
}
function onWheel(ev) {
  if (ev.target.closest('.tour')) return;
  ev.preventDefault();
  var p = local(ev);
  if (ev.ctrlKey || ev.metaKey) zoomAt(p.x, p.y, Math.exp(-ev.deltaY * (ev.deltaMode ? 0.05 : 0.0022)));
  else { stopView(); var u = ev.deltaMode ? 30 : 1; S.view.x -= ev.deltaX * u; S.view.y -= ev.deltaY * u; applyView(); }
}

/* --- selection, opening, the keyboard ------------------------------------------------------------- */
/* mark a node: the box that is marked is the nearest box at or above it, the panel shows the node itself */
function select(i) {
  var prev = S.sel, n = i >= 0 ? N[i] : null, b = n ? boxAbove(n) : null;
  S.sel = b ? b._i : -1; S.pan = i;
  if (prev >= 0 && N[prev]._el) stateOf(N[prev]);
  if (b && b._el) stateOf(b);
  if (b) dom.view.setAttribute('aria-activedescendant', 'n' + b._i); else dom.view.removeAttribute('aria-activedescendant');
  markLinks();
  if (n) {
    if (!dom.exp.hidden) {
      dom.exp.hidden = true;
      $('expbtn')?.setAttribute('aria-pressed', 'false');
    }
    if (constantDockOpen()) notifyConstantSelection(n);
    else showPanel(n);
  }
  setHash(n);
}
function toggle(n, open) {
  var want = open == null ? !n._open : open;
  if (want === n._open || (want && !canOpen(n))) return false;
  n._open = want;
  routeOpened.delete(n);
  if (!want) S.allOpen = false;
  return true;
}
/* a click on a box: open it, or fold it when it is already the marked one */
function activate(n) {
  var was = S.sel === n._i && S.pan === n._i, changed = false;
  if (constantDockOpen()) document.dispatchEvent(new Event('bz-constant-close'));
  if (canOpen(n) && (!n._open || was)) changed = toggle(n);
  select(n._i);
  layout(changed && n._open ? around(n, n._d <= 1) : function () { return viewOf([n], false, n); });
}
/* open the way to a node, mark its box and bring it to the middle */
function reveal(i) {
  var b = boxAbove(N[i]), c = b;
  if (b.k !== 'comparison' && b.k !== 'stage') routeOpened.delete(stageOf(b));
  while (c.p >= 0) { c = N[c.p]; c._open = true; }
  select(i);
  layout(constantSteps.has(b._i) ? function () { return fitConstantSteps(b); } :
    function () { return viewOf([b].concat(b._open ? kids(b) : []), true, b); });
}
function foldAll() {
  S.allOpen = false;
  routeOpened.clear();
  for (var a = 0; a < N.length; a++) N[a]._open = false;
  N[0]._open = true;
}
function openBranches(n) {
  var children = kids(n);
  n._open = children.length > 0;
  children.forEach(openBranches);
}
function lastShown(n) { while (n._open && kids(n).length) { var ks = kids(n); n = ks[ks.length - 1]; } return n; }
function nextShown(n) {
  if (n._open && kids(n).length) return kids(n)[0];
  while (n._d > 1) {
    var p = N[n.p], ks = kids(p), at = ks.indexOf(n);
    if (at + 1 < ks.length) return ks[at + 1];
    n = p;
  }
  return null;
}
function onKey(ev) {
  if (ev.target !== dom.view || ev.altKey || ev.ctrlKey || ev.metaKey) return;
  var k = ev.key, n = S.sel >= 0 ? N[S.sel] : null, go = null, opened = false;
  if (k === '+' || k === '=') { zoomAt(dom.view.clientWidth / 2, dom.view.clientHeight / 2, 1.25); return; }
  if (k === '-') { zoomAt(dom.view.clientWidth / 2, dom.view.clientHeight / 2, 0.8); return; }
  if (k === 'f') { viewTo(fitAll()); return; }
  if (k === 'Home') go = N[0];
  else if (k === 'Enter' || k === ' ') {
    ev.preventDefault();
    activate(n || N[0]);
    return;
  } else if (!n) { if (/^Arrow/.test(k)) go = N[0]; }
  else if (n._d === 0) {                                     // the theorem: down to the first step under it
    if (k === 'ArrowDown') { opened = toggle(n, true); go = kids(n).filter(function (s) { return (s.ly || 1) === 1; })[0]; }
  } else if (n._d === 1) {                                   // a step: along its layer, or along a link
    var row = (N[0]._rows || []).filter(function (r) { return r.indexOf(n) >= 0; })[0] || [n], at = row.indexOf(n);
    if (k === 'ArrowLeft') go = row[at - 1];
    else if (k === 'ArrowRight') go = row[at + 1];
    else if (k === 'ArrowUp') go = N[(S.up[n._i] || [0])[0]];
    else if (k === 'ArrowDown') go = n._open && kids(n).length ? kids(n)[0] : S.down[n._i] ? N[S.down[n._i][0]] : null;
  } else {                                                   // a box of a list
    var p = N[n.p], sibs = kids(p), here = sibs.indexOf(n);
    if (k === 'ArrowUp') go = here > 0 ? lastShown(sibs[here - 1]) : p;
    else if (k === 'ArrowDown') go = nextShown(n);
    else if (k === 'ArrowRight' && canOpen(n)) { if (n._open) go = kids(n)[0]; else { opened = toggle(n, true); go = n; } }
    else if (k === 'ArrowLeft') { if (n._open) { toggle(n, false); opened = true; go = n; } else go = p; }
  }
  if (!go) return;
  ev.preventDefault();
  select(go._i);
  var target = go;
  layout(opened && target._open ? around(target, false) : function () { return viewOf([target], false, target); });
}
function setHash(n) {
  var key = '';
  if (n && n.k === 'stage') key = n.sec;
  else if (n && n.k === 'step') key = node(n.p).sec + '#' + plain(n.t);
  else if (n && n.nm && n.k === 'decl') key = byName[n.nm] === n ? n.nm : n.nm + '@' + D.files[n.f];
  try { history.replaceState(null, '', location.pathname + location.search + (key ? '#at=' + encodeURIComponent(key) : '')); }
  catch (e) { /* a browser that does not let a page from a folder change its address */ }
}

/* --- the panel -------------------------------------------------------------------------------------- */
function fileUrl(f, line) {
  var path = D.files[f], base = D.repo.blob + path;
  (D.libraries || []).forEach(function (L) { if (L.blob && path.indexOf(L.id + '/') === 0) base = L.blob + path.slice(L.id.length + 1); });
  return base + (line ? '#L' + line : '');
}
function fileName(f) {
  var path = D.files[f];
  (D.libraries || []).forEach(function (L) { if (path.indexOf(L.id + '/') === 0) path = path.slice(L.id.length + 1); });
  return path;
}
function out(href, text) { var a = el('a', null, text); a.href = href; a.target = '_blank'; a.rel = 'noopener'; return a; }
function jump(i, text) {
  var a = el('a');
  a.href = '#';
  rich(text == null ? named(node(i)) : text, a);
  a.addEventListener('click', function (ev) { ev.preventDefault(); reveal(i); });
  return a;
}
function shortName(n) { return n.nm ? n.nm.split('.').slice(-2).join('.') : ''; }
function para(P, text, cls) { String(text || '').split('\n').forEach(function (t) { if (t) P.appendChild(rich(t, el('p', cls))); }); }
function head(P, text) { P.appendChild(el('h2', null, text)); }
function stageOf(n) { while (n && n.k !== 'stage' && n.p >= 0) n = node(n.p); return n && n.k === 'stage' ? n : null; }
function steps() { return D.steps || D.tour.length - 1; }      // a step of the strategy can have two sections
function kindLine(n) {
  var st = stageOf(n);
  switch (n.k) {
    case 'root': return 'The theorem';
    case 'stage': return n.bg ? 'Shared background' : 'Step ' + n.num + ' of ' + steps();
    case 'comparison': return n.details.bridge ? 'Statement bridge' : KIND.comparison;
    case 'step': return (n.lean ? 'How Lean states it' : 'Part') + (st ? ' · ' + (st.bg ? 'background' : 'step ' + st.num) : '');
    case 'claim': return 'Claim of the proof outline';
    case 'decl': return (KEYWORD[n.dk] || 'Lean declaration') + (n.lib ? ' of ' + n.lib : '');
    case 'ext': return n.lib ? 'Theorem of ' + n.lib : 'Lean declaration outside the closure';

    default: return KIND[n.k] || '';
  }
}
function crumbs(n) {
  var c = el('div', 'crumbs'), chain = [], up = n;
  while (up.p >= 0) { up = node(up.p); chain.unshift(up); }
  chain.forEach(function (a) {
    c.appendChild(jump(a._i, a.k === 'root' ? 'Theorem' : named(a)));
    c.appendChild(document.createTextNode(' / '));
  });
  c.appendChild(rich(n.k === 'root' ? 'Theorem' : named(n), el('b')));
  return c;
}
var MORE = 200;                                  // entries that "show more" adds to a list
function list(P, ids, limit) {
  var ul = el('ul'), more = null;
  function add(from, to) {
    for (var a = from; a < to; a++) {
      var t = N[ids[a]], li = el('li');
      li.appendChild(jump(ids[a]));
      var notes = [t.nm ? shortName(t) : '', t.lib || ''].filter(Boolean);
      if (notes.length) { li.appendChild(document.createTextNode(' ')); li.appendChild(el('small', null, notes.join(' · '))); }
      ul.insertBefore(li, more);
    }
  }
  if (ids.length > limit) {                      // a long list comes in portions
    more = el('li');
    var b = el('a', null, 'show more'), shown = limit;
    b.href = '#';
    b.addEventListener('click', function (ev) {
      ev.preventDefault();
      add(shown, Math.min(shown + MORE, ids.length));
      shown += MORE;
      if (shown >= ids.length) ul.removeChild(more);
    });
    more.appendChild(b); ul.appendChild(more);
  }
  add(0, Math.min(limit, ids.length));
  P.appendChild(ul);
}
/* a box that is marked only because it differs from the original route: no row names it as a carrier, and
   it stands under no box that is marked with what is under it */
function computedOnly(n) { return !!n.rc && !n.rn && !(n.p >= 0 && node(n.p)._rti); }
function routeBadges(P, n) {
  if (n._rt === 2) { P.appendChild(el('span', 'badge r2', '◇ Earlier Lean proof')); return; }
  if (n._rt === 1) { P.appendChild(el('span', 'badge r1', computedOnly(n) ? '◆ differs from the original route' : '◆ other route than the paper')); return; }
  if (n.k === 'stage') {
    if (n.dr) n.dr.forEach(function (r) { P.appendChild(el('span', 'badge r1', '◆ other route: ' + plain(D.differences[r].one))); });
    else if (!n.bg && D.differences.length) P.appendChild(el('span', 'badge', "paper's route"));
  } else if (n.k === 'step' && D.differences.length && !n.lean) {
    P.appendChild(el('span', 'badge', (n._rsub & 2) ? "paper's route, with another route inside (◆)" : "paper's route"));
  }
}
function differenceRows(P, n) {
  if (n.dv) {                                   // a row of another step, through a declaration that stands here
    head(P, 'Marked boxes here that belong to another step');
    var ul = el('ul');
    n.dv.forEach(function (r) {
      var row = D.differences[r], li = el('li'), here = row.nodes.filter(function (i) { var s = stageOf(N[i]); return s && s._i === n._i; });
      li.appendChild(rich(row.title + ': ', el('span')));
      here.slice(0, 4).forEach(function (i, at) { if (at) li.appendChild(document.createTextNode(', ')); li.appendChild(jump(i, shortName(N[i]) ? '`' + shortName(N[i]) + '`' : plain(N[i].t))); });
      if (here.length > 4) li.appendChild(document.createTextNode(' and others'));
      ul.appendChild(li);
    });
    P.appendChild(ul);
  }
  if (!n.dr) return;
  head(P, n.k === 'stage' ? 'Paper and Lean' : computedOnly(n) ? 'Compared with the earlier Lean proof' : 'Another route than the paper');
  n.dr.forEach(function (r) {
    var row = D.differences[r], box = el('div', 'row r1');
    box.appendChild(rich(row.title, el('h3')));
    if (n.rc && n.rc[0] === r) {                 // marked by the comparison with the original route
      var why = el('p', 's');
      if (n.rc[1] === 1) {
        why.appendChild(document.createTextNode('This box is marked because its text differs from the declaration of this name in the original route'));
        if (n.rc[2] >= 0) { why.appendChild(document.createTextNode(': ')); why.appendChild(jump(n.rc[2])); why.appendChild(document.createTextNode('.')); }
        else why.appendChild(document.createTextNode(', which the original theorem does not use.'));
      } else why.appendChild(document.createTextNode('This box is marked because the original files have no declaration of this name.'));
      box.appendChild(why);
    }
    box.appendChild(el('span', 'w', 'In the paper'));
    box.appendChild(rich(row.paper, el('p')));
    box.appendChild(el('span', 'w', 'In the Lean proof'));
    box.appendChild(rich(row.lean, el('p')));
    var links = el('p', 's');
    row.nodes.slice(0, 9).forEach(function (i, at) {
      if (i === n._i) return;
      if (links.childNodes.length) links.appendChild(document.createTextNode(' · '));
      links.appendChild(jump(i, at === 0 ? 'show in the graph' : shortName(N[i]) ? '`' + shortName(N[i]) + '`' : plain(N[i].t)));
    });
    if (row.nodes.length > 9) links.appendChild(document.createTextNode(' · and others'));
    if (row.original && row.original.node != null && row.original.node !== n._i) {
      if (links.childNodes.length) links.appendChild(document.createTextNode(' · '));
      links.appendChild(jump(row.original.node, '◇ Earlier Lean proof'));
    }
    if (links.childNodes.length) box.appendChild(links);
    P.appendChild(box);
  });
}
/* one small line at the foot of the panel: the size in Lean of what the box stands for */
function sizeLine(P, n) {
  var size = n.on || n.n;
  if (!size || !size[0]) return;
  P.appendChild(el('p', 'size', 'In Lean: ' + (size[0] > 1 ? plural(size[0], 'declaration') + ', ' : '') + plural(size[1], 'line') + '.'));
}
function proofIntro(P, n) {
  var step = n.k === 'stage' && currentReading(n);
  if (step && step.text) addHtml(P, step.text);
  else if (n.k === 'root' && reading.intro) addHtml(P, reading.intro);
  else if (n.x) para(P, n.x);
  else if (n.one) para(P, n.one);
  if (n.k === 'root' && n.strategy?.length) {
    head(P, 'Proof strategy');
    n.strategy.forEach(function (text) { para(P, text); });
  }
}
function showPanel(n) {
  var P = clear(dom.panel), a;
  P.hidden = false; P.scrollTop = 0;
  var x = el('button', 'x', 'Close');
  x.type = 'button'; x.setAttribute('aria-label', 'Close the panel');
  x.addEventListener('click', function () { P.hidden = true; select(-1); });
  P.appendChild(x);
  P.appendChild(crumbs(n));
  P.appendChild(el('div', 'k', kindLine(n) + (n.k === 'root' || n.k === 'stage'
    ? (S.route === 'paper' ? ' · Original paper' : ' · Lean') : '')));
  var h1 = el('h1'), no = numberEl(n, n.k === 'stage' && !n.bg ? 'Step ' : '');
  if (no) h1.appendChild(no);
  if (plain(titleOf(n)).length > 64) h1.className = 'long';
  P.appendChild(rich(titleOf(n), h1));
  if (n.k === 'comparison') {
    if (n.details.change && (S.route === 'lean' || n.details.bridge)) {
      head(P, n.details.bridge ? 'What Lean checks' : 'Exact change');
      para(P, n.details.change);
      head(P, n.details.bridge ? 'Why the bridge is needed' : 'Why it matters');
      para(P, n.details.why);
    }
    head(P, 'Original paper');
    addHtml(P, '<p>' + n.comparison.paper + '</p>');
    if (S.route === 'lean' || n.details.bridge) {
      head(P, 'Our Lean route');
      addHtml(P, '<p>' + n.comparison.lean + '</p>');
      var match = D.differences.find(function (row) { return plain(row.title) === plain(n.comparison.title); });
      var declarations = match ? match.nodes.filter(function (i) { return N[i].nm; }) : [];
      if (declarations.length) { head(P, 'Lean declarations'); list(P, declarations, 5); }
    }
    if (n.details.links) {
      head(P, 'Sources');
      var links = el('ul');
      n.details.links.forEach(function (source) {
        var item = el('li');
        item.appendChild(out(source[1], source[0]));
        links.appendChild(item);
      });
      P.appendChild(links);
    }
    var reference = currentReading(n);
    if (reference) addHtml(P, reference.source);
    return;
  }
  if (S.route === 'paper') {
    proofIntro(P, n);
    if (n.k === 'root') {
      head(P, 'Proof steps');
      list(P, n.c, n.c.length);
    } else if (n.k === 'stage') {
      list(P, n.comparisons.map(function (branch) { return branch._i; }), n.comparisons.length);
    }
    var paperStep = currentReading(n);
    if (paperStep?.source) addHtml(P, paperStep.source);
    else papers(P, n);
    if (n.k === 'root') P.appendChild(out('notes.html', 'Theorem and sources'));
    return;
  }
  if (routeOpened.has(n)) {
    var full = el('button', 'btn', 'Show Lean proof steps');
    full.type = 'button';
    full.addEventListener('click', function () {
      var keepView = keepRouteView(n);
      routeOpened.delete(n);
      layout(keepView);
      showPanel(n);
    });
    P.appendChild(full);
  }
  var badges = el('div');
  if (n.k !== 'stage') routeBadges(badges, n);
  D.tags.forEach(function (t, i) {
    if (!(n._own & (1 << i))) return;
    var b = el('button', 'badge tag', t.label);
    b.type = 'button'; b.title = t.question || '';
    b.addEventListener('click', function () { setMode({ type: 'tag', i: i }, true); });
    badges.appendChild(b);
  });
  if (badges.childNodes.length) P.appendChild(badges);
  if (S.exp) experimentNote(P, n);


  if (n.k === 'decl' || n.k === 'odecl' || n.k === 'ext') {
    var p1 = el('p', 'lean');
    if (n.nm) p1.appendChild(el('code', null, n.nm));
    if (n.f != null) { p1.appendChild(document.createTextNode('  ')); p1.appendChild(out(fileUrl(n.f, n.l), fileName(n.f) + (n.l ? ':' + n.l : ''))); }
    else if (n.url) { p1.appendChild(document.createTextNode('  ')); p1.appendChild(out(n.url, 'source')); }
    P.appendChild(p1);
    if (n.x) { head(P, 'What it says'); para(P, n.x); }
    if (n.st) { head(P, 'Lean statement'); P.appendChild(el('pre', null, n.st)); }
    if (n.k === 'decl') {
      /* why it is here, in one sentence where one is true without a qualifier: the words of the proof outline,
         or the declaration through which alone the main theorems use it (its dominator; the rule of places is in
         the generator). A declaration whose place and whose uses disagree (dd) gets no sentence. */
      var up2 = node(n.p), why = el('p', 's');
      var owner = up2.k === 'decl' ? up2 : up2.k === 'file' && up2.part ? node(up2.p) : n.dm > 0 ? N[n.dm] : null;
      if (n.dd) why = null;
      else if (n.w || up2.k === 'claim') rich('The proof outline names it: ' + (n.w || up2.w) + '.', why);
      else if (owner) { why.appendChild(document.createTextNode('The main theorems use it only through ')); why.appendChild(jump(owner._i)); why.appendChild(document.createTextNode('.')); }
      else if (n.lib) why.appendChild(document.createTextNode('A declaration of the library ' + n.lib + ' that the proof uses.'));
      else why = null;
      var us = usersOf(n._i);
      if (why || us.length) head(P, 'Why it is here');
      if (why) P.appendChild(why);
      if (us.length) { para(P, 'Used directly by:', 's'); list(P, us, 5); }
      if (n.u && n.u.length) {
        var su = n.u.slice(0, n.us || 0), pu = n.u.slice(n.us || 0).filter(function (j) { return j !== 0; });
        if (su.length) { head(P, 'Its statement mentions'); list(P, su, 6); }
        if (pu.length) { head(P, n.dk === 'theorem' || n.dk === 'lemma' ? 'Its proof uses' : 'Its body uses'); list(P, pu, 6); }
      }
      if (n.cc) para(P, 'Its proof runs ' + (n.cc > 1 ? 'certified computations' : 'a certified computation') + ' (`cega`, `decide +kernel` or FloatLib\'s `interval`): the kernel checks ' + (n.cc > 1 ? 'them' : 'it') + '.', 's');
      under(P, n, 'Behind it');
      mathlib(P, n);
    }
    if (n.k === 'odecl') {
      if (n.eq != null) {                        // compared with the default route by the generator (original_closure)
        head(P, 'Against the default route');
        var cmp = el('p', 's');
        if (n.eq === 1) {
          cmp.appendChild(document.createTextNode('The same text as ')); cmp.appendChild(jump(n.df));
          cmp.appendChild(document.createTextNode(' in the default route.' + (n.tn ? ' It names a declaration whose text differs, so it can say something else.' : '')));
        }
        else if (n.eq === 0) { cmp.appendChild(document.createTextNode('Another text than ')); cmp.appendChild(jump(n.df)); cmp.appendChild(document.createTextNode(' in the default route.')); }
        else cmp.appendChild(document.createTextNode('The default route uses no declaration of this name.'));
        P.appendChild(cmp);
      }
      var up3 = node(n.p), own3 = up3.k === 'file' ? node(up3.p) : up3, us3 = usersOf(n._i);
      if (own3.k === 'odecl' || us3.length) head(P, 'Why it is here');
      if (own3.k === 'odecl') {
        var why3 = el('p', 's');
        why3.appendChild(document.createTextNode('In the original route, the theorem uses it only through '));
        why3.appendChild(jump(own3._i));
        why3.appendChild(document.createTextNode('.'));
        P.appendChild(why3);
      }
      if (us3.length) { para(P, 'Used directly by, in the original route:', 's'); list(P, us3, 5); }
      if (n.u && n.u.length) {
        var su3 = n.u.slice(0, n.us || 0), pu3 = n.u.slice(n.us || 0);
        if (su3.length) { head(P, 'Its statement mentions'); list(P, su3, 6); }
        if (pu3.length) { head(P, n.dk === 'theorem' || n.dk === 'lemma' ? 'Its proof uses' : 'Its body uses'); list(P, pu3, 6); }
      }
      under(P, n, 'Behind it');
    }
    (n.sa || []).forEach(function (s) { statementBox(P, D.statements[s]); });
    differenceRows(P, n);
    papers(P, n);
    sizeLine(P, n);
    return;
  }
  proofIntro(P, n);
  if (n.k === 'root') {
    head(P, 'Proof steps');
    list(P, n.c, n.c.length);
    head(P, 'The Lean theorems');
    (n.decls || []).forEach(function (d) {
      var p2 = el('p', 'lean');
      p2.appendChild(el('code', null, d.nm)); p2.appendChild(document.createTextNode('  '));
      p2.appendChild(out(fileUrl(d.f, d.l), fileName(d.f) + ':' + d.l));
      P.appendChild(p2);
      if (d.x) para(P, d.x);
    });
    if (reading.relations && reading.relations.length) {
      head(P, 'How the results fit together');
      reading.relations.forEach(function (q) {
        var box = el('details', 'pg-more');
        box.appendChild(el('summary', null, q.title + ' · ' + q.count + ' tagged theorems'));
        var tops = el('ul');
        q.tops.forEach(function (t) {
          var li = el('li');
          li.appendChild(t.url ? out(t.url, t.name) : el('code', null, t.name));
          li.appendChild(el('small', null, ' ' + t.scope));
          if (t.uses.length) li.appendChild(el('span', 'pg-source', 'uses ' + t.uses.join(', ')));
          tops.appendChild(li);
        });
        box.appendChild(tops);
        if (q.again.length) {
          box.appendChild(el('p', 'pg-meta', 'Statements of earlier theorems that are proved again from these:'));
          var again = el('ul');
          q.again.forEach(function (t) {
            var li = el('li');
            li.appendChild(t.url ? out(t.url, t.name) : el('code', null, t.name));
            if (t.from.length) li.appendChild(el('span', 'pg-source', 'from ' + t.from.join(', ')));
            again.appendChild(li);
          });
          box.appendChild(again);
        }
        box.appendChild(out('what-changes.html#fit-' + q.id, 'All ' + q.count + ' tagged theorems of this question'));
        P.appendChild(box);
      });
    }
    papers(P, n);
    P.appendChild(out('notes.html', 'Theorem and sources'));
    return;
  }
  if (n.f != null) { var pf = el('p', 'lean'); pf.appendChild(out(fileUrl(n.f, n.l), fileName(n.f) + (n.l ? ':' + n.l : ''))); if (n.nm) { pf.appendChild(document.createTextNode('  ')); pf.appendChild(el('code', null, n.nm)); } P.appendChild(pf); }
  differenceRows(P, n);
  papers(P, n);
  if (n.k === 'stage') { stepLinks(P, n); stepLean(P, n); }
  else under(P, n, n.k === 'claim' ? 'Its declarations' : n.k === 'step' ? 'Declarations named here' : 'Under it');
  if (n.code) {
    head(P, 'Lean folders');
    var ul = el('ul');
    n.code.forEach(function (path) {
      var li = el('li'), base = D.repo.url + '/tree/' + D.repo.commit + '/' + path;
      (D.libraries || []).forEach(function (L) { if (L.url && path.indexOf(L.id + '/') === 0) base = L.url + '/tree/' + L.revision + '/' + path.slice(L.id.length + 1); });
      li.appendChild(out(base, path)); ul.appendChild(li);
    });
    P.appendChild(ul);
  }
  sizeLine(P, n);
}
function papers(P, n) {
  if (!n.pp || !n.pp.length) return;
  head(P, 'In the paper');
  var ul = el('ul');
  var cite = D.source && D.source.short ? D.source.short + ', ' : '';             // the paper by author and year
  n.pp.forEach(function (link) { var li = el('li'); li.appendChild(out(link[1], cite + plain(link[0]))); ul.appendChild(li); });
  P.appendChild(ul);
}
function statementBox(P, s) {
  head(P, 'Compared with the paper, clause by clause');
  var box = el('div', 'row');
  box.appendChild(rich('Statement ' + s.number + ' of the proof outline. ' + s.title, el('h3')));
  box.appendChild(rich(s.verdict, el('p')));

  P.appendChild(box);
}
/* the theorems of Mathlib that a declaration cites, in its statement or its proof term: a list from the second
   data file, when it is asked for (what the list leaves out is said in the generator, Builder.mathlib) */
function mathlib(P, n) {
  if (!n.mx) return;
  head(P, 'Mathlib');
  var lead = el('p', 's'), more = el('a', null, 'Show the theorems of Mathlib that it cites'), holder = el('div');
  more.href = '#';
  more.addEventListener('click', function (ev) {
    ev.preventDefault();
    loadExt(function () {
      var x = extData(), ids = x.by[n._i] || [], ul = el('ul'), docs = null;
      (D.libraries || []).forEach(function (L) { if (L.docs) docs = L.docs; });
      ids.forEach(function (j) {
        var li = el('li'), name = x.names[j];
        if (docs) li.appendChild(out(docs + encodeURIComponent(name) + '#doc', name)).className = 'mono';
        else li.appendChild(el('code', null, name));
        if (x.doc && x.doc[j]) li.appendChild(el('small', null, ' ' + plain(x.doc[j])));
        ul.appendChild(li);
      });
      clear(holder).appendChild(ul);
      if (lead.parentNode) P.removeChild(lead);
    });
  });
  lead.appendChild(more);
  P.appendChild(lead); P.appendChild(holder);
}
/* what stands under a node and has no box of its own: a list */
function under(P, n, title) {
  var ids = (n.c || []).filter(function (i) { return !isBox(N[i]); });
  if (!ids.length) return;
  head(P, title);
  list(P, ids, 12);
}
/* a step among the steps, in plain words: the steps that it uses and the steps that use it, as the lines of the
   graph show them (a link of the generator along the lines, drawn or not, or an arrow of the figure of the proof
   in words), and apart the steps of which it uses a result against the lines. How uses are counted and which way
   a line runs is said in the generator (Builder.step_graph), not on the page. */
function stepLinks(P, n) {
  var uses = {}, used = {}, also = {};
  (D.links || []).forEach(function (L) { if (L.v.length) { if (L.a === n._i) uses[L.b] = 1; if (L.b === n._i) used[L.a] = 1; } });
  (D.figure || []).forEach(function (F) { if (F.a === n._i) uses[F.b] = 1; if (F.b === n._i) used[F.a] = 1; });
  (D.against || []).forEach(function (L) { if (L.a === n._i && !uses[L.b]) also[L.b] = 1; });
  [['Uses ', uses], ['Used by ', used], ['Also uses results that the proof names in ', also]].forEach(function (part) {
    var ids = Object.keys(part[1]).map(Number).sort(function (a, b) { return a - b; });
    if (!ids.length) return;
    var p = el('p', 's');
    p.appendChild(document.createTextNode(part[0]));
    ids.forEach(function (i, at) {
      if (at) p.appendChild(document.createTextNode(', '));
      p.appendChild(jump(i, i === 0 ? 'the theorem' : null));
    });
    p.appendChild(document.createTextNode('.'));
    P.appendChild(p);
  });
}
/* what Lean adds to a step and has no box: the part "In Lean", and the declarations one by one */
function stepLean(P, n) {
  n.c.forEach(function (i) {
    var c = N[i];
    if (c.k !== 'step' || !c.lean) return;
    P.appendChild(el('h2')).appendChild(jump(i, numberOf(c) + ' ' + c.t));
    para(P, c.x || '');
    under(P, c, 'Declarations named there');
  });
  var pool = n.c.map(function (i) { return N[i]; }).filter(function (c) { return c.k === 'pool'; })[0], namedHere = [];
  (function walk(c) { c.c.forEach(function (i) { var m = N[i]; if (m.k === 'claim' || m.k === 'ext' || (m.k === 'decl' && m.nd)) namedHere.push(i); else if (m.k === 'step') walk(m); }); })(n);
  if (!namedHere.length && !pool) return;
  head(P, 'In Lean, declaration by declaration');
  var p = el('p', 's'), show = el('a', null, 'Show the Lean declarations of this step'), holder = el('div');
  show.href = '#';
  show.addEventListener('click', function (ev) {
    ev.preventDefault();
    P.removeChild(p);
    if (namedHere.length) {
      holder.appendChild(el('p', 's', 'Lean declarations:'));
      list(holder, namedHere, 400);
    }
    if (pool) {
      holder.appendChild(el('p', 's')).appendChild(jump(pool._i, numberOf(pool) + ' Supporting definitions and lemmas, by folder and file:'));
      list(holder, pool.c, 400);
    }
  });
  p.appendChild(show);
  P.appendChild(p); P.appendChild(holder);
}
/* --- search ------------------------------------------------------------------------------------------ */
var index = null, hits = [], hit = -1;
function placeOf(n) {
  var st = stageOf(n), parts = [];
  if (st) parts.push(st.bg ? 'Background' : 'Step ' + st.num);
  var c = n;
  while (c.p >= 0 && c.k !== 'step' && c.k !== 'stage') c = node(c.p);
  if (c.k === 'step' && c !== n) parts.push(plain(c.t));
  return parts.join(' / ');
}
function find(q) {
  var words = q.toLowerCase().split(/\s+/).filter(Boolean), a, b;
  if (!words.length || !D) return [];
  if (!index) {
    var rank = { stage: 0, step: 1, claim: 2, original: 2, file: 4, decl: 5, ext: 5 };
    index = [];
    for (a = 1; a < N.length; a++) {
      var n = N[a];
      if (n.k === 'file' && n.part) continue;          // the same file again, under a declaration
      index.push({ i: a, s: (plain(n.t) + ' ' + methodOf(n) + ' ' + (n.nm || '') + ' ' + (n.w ? plain(n.w) : '')).toLowerCase(),
        r: n.k === 'decl' && n.nd ? 3 : rank[n.k] == null ? 6 : rank[n.k] });
    }
  }
  var found = [];
  for (a = 0; a < index.length && found.length < 800; a++) {
    var kind = N[index[a].i].k;
    if (S.route === 'paper' && kind !== 'comparison' && kind !== 'stage') continue;
    var s = index[a].s, ok = true;
    for (b = 0; b < words.length; b++) if (s.indexOf(words[b]) < 0) { ok = false; break; }
    if (ok) found.push(index[a]);
  }
  found.sort(function (x, y) { return x.r - y.r || x.s.length - y.s.length; });
  return found.slice(0, 14);
}
function showHits() {
  var R = clear(dom.results);
  hits = find(dom.q.value); hit = hits.length ? 0 : -1;
  if (!dom.q.value.trim()) { closeHits(); return; }
  if (!hits.length) R.appendChild(el('li', null, 'Nothing found.'));
  hits.forEach(function (h, k) {
    var n = N[h.i], li = el('li');
    li.setAttribute('role', 'option'); li.id = 'hit' + k;
    li.appendChild(rich(named(n), el('span', 'r1')));
    li.appendChild(el('span', 'r2', [kindLine(n), placeOf(n), n.nm ? shortName(n) : ''].filter(Boolean).join(' · ')));
    li.addEventListener('pointerdown', function (ev) { ev.preventDefault(); goHit(k); });
    R.appendChild(li);
  });
  R.hidden = false;
  dom.q.setAttribute('aria-expanded', 'true');
  markHit();
}
function markHit() {
  var items = dom.results.children;
  for (var k = 0; k < items.length; k++) items[k].setAttribute('aria-selected', k === hit ? 'true' : 'false');
  if (hit >= 0 && items[hit]) { dom.q.setAttribute('aria-activedescendant', 'hit' + hit); items[hit].scrollIntoView({ block: 'nearest' }); }
}
function closeHits() { dom.results.hidden = true; dom.q.setAttribute('aria-expanded', 'false'); dom.q.removeAttribute('aria-activedescendant'); }
function goHit(k) {
  if (k < 0 || k >= hits.length) return;
  closeHits();
  reveal(hits[k].i);
  dom.view.focus({ preventScroll: true });
}

/* --- the chips: where is the force, where is the multiscale, where is the other route ---------------- */
function keepRouteView(selected) {
  var view = { ...S.view };
  var centerX = dom.view.clientWidth / 2, centerY = dom.view.clientHeight / 2;
  var anchor = null, best = Infinity;
  for (var n of S.shown) {
    if ((n.k !== 'stage' && n.k !== 'root') || n._cx == null) continue;
    var x = view.x + (n._cx + n._w / 2) * view.k;
    var y = view.y + (n._cy + n._h / 2) * view.k;
    if (x < 0 || x > 2 * centerX || y < 0 || y > 2 * centerY) continue;
    var distance = n === selected ? -1 : Math.hypot(x - centerX, y - centerY);
    if (distance < best) { best = distance; anchor = n; }
  }
  if (!anchor) return function () { return view; };
  var left = anchor._cx, top = anchor._cy;
  return function () {
    return { x: view.x + (left - anchor._x) * view.k,
      y: view.y + (top - anchor._y) * view.k, k: view.k };
  };
}
function setProofRoute(route, expandChanges = true) {
  if (S.route === route) return;
  if (S.exp || !dom.exp.hidden) closeExperiments();
  if (S.mode) setMode(S.mode);
  var current = S.pan >= 0 ? N[S.pan] : null;
  var stage = current && stageOf(current);
  var keepView = keepRouteView(stage || current);
  S.route = route;
  dom.view.dataset.route = route;
  index = null;
  updateRouteControls();
  if (S.allOpen) openBranches(N[0]);
  else if (route === 'lean' && expandChanges) {
    N[0].c.map(node).forEach(function (n) {
      if (n.hasChanges && !n._open) {
        n._open = true;
        routeOpened.add(n);
      }
    });
  } else if (route === 'paper') {
    routeOpened.forEach(function (n) { n._open = false; });
  }
  if (route === 'paper') routeOpened.clear();
  N[0].c.map(node).forEach(function (n) {
    if (!n._el) return;
    var subtitle = n._el.querySelector('.b');
    if (subtitle) subtitle.textContent = methodOf(n);
    n._h = 0;
  });
  if (current) select(stage && stage._i || 0);
  layout(keepView);
}
function updateRouteControls() {
  var lean = S.route === 'lean';
  var changes = new Set(N[0].c.map(node).flatMap(function (n) {
    return n.comparisons.filter(function (box) { return !box.details.bridge; })
      .map(function (box) { return box.comparison.title + '\n' + box.comparison.paper; });
  })).size;
  $('route-switch').checked = lean;
  $('route-summary').textContent = lean ? plural(changes, 'documented difference') : 'Original paper';
  dom.q.placeholder = lean ? 'Search steps and Lean names ( / )' : 'Search paper steps ( / )';
}
function buildChips() {
  var C = clear(dom.chips);
  var label = el('label', 'route-switch');
  var toggle = el('input');
  toggle.id = 'route-switch';
  toggle.type = 'checkbox';
  toggle.setAttribute('role', 'switch');
  toggle.setAttribute('aria-describedby', 'route-summary');
  toggle.addEventListener('change', function () {
    setProofRoute(toggle.checked ? 'lean' : 'paper');
  });
  label.append(toggle, el('span', null, 'Our Lean route'));
  var summary = el('span', 'route-summary');
  summary.id = 'route-summary';
  summary.setAttribute('aria-live', 'polite');
  C.append(label, summary);
  var proof = el('button', 'chip', 'Proof steps');
  proof.type = 'button';
  proof.addEventListener('click', function () { select(S.pan >= 0 ? S.pan : 0); });
  C.appendChild(proof);
  if (reading.experiments.length) {
    var experiments = el('button', 'chip', 'Thought experiments');
    experiments.type = 'button'; experiments.id = 'expbtn';
    experiments.setAttribute('aria-pressed', String(!dom.exp.hidden));
    experiments.addEventListener('click', function () {
      if (dom.exp.hidden) openExperiments(); else closeExperiments();
    });
    C.appendChild(experiments);
  }
  updateRouteControls();
}
function sameMode(a, b) { return !!a && !!b && a.type === b.type && a.i === b.i && a.r === b.r; }
/* the boxes and declarations that carry a tag, in the order of the proof */
function tagged(i) {
  var found = [];
  (function walk(n) {
    if (n._own & (1 << i)) found.push(n);
    if (n._sub & (1 << i)) for (var a = 0; a < n.c.length; a++) walk(N[n.c[a]]);
  })(N[0]);
  return found;
}
function setMode(m, keep) {
  if (sameMode(S.mode, m)) { if (keep) return; m = null; }
  S.mode = m;
  if (m && S.exp) closeExperiments();
  var chips = dom.chips.querySelectorAll('.chip');
  for (var a = 0; a < chips.length; a++) if (chips[a]._m) chips[a].setAttribute('aria-pressed', sameMode(chips[a]._m, m) ? 'true' : 'false');
  var c = dom.view.classList;
  c.toggle('hl', !!m); c.toggle('r1', !!m && m.type === 'route' && m.r === 1); c.toggle('r2', !!m && m.type === 'route' && m.r === 2);
  if (!m) { layout(null); return; }
  /* what is open stays open: the boxes on the screen that carry the mark are highlighted, a box that holds
     marked boxes or declarations further down gets a bar on top, and the panel lists every place */
  select(-1);
  showMode(m);
  layout(null);
}
function showMode(m) {
  var P = clear(dom.panel);
  P.hidden = false; P.scrollTop = 0;
  var x = el('button', 'x', 'Close');
  x.type = 'button'; x.setAttribute('aria-label', 'Close the panel');
  x.addEventListener('click', function () { P.hidden = true; });
  P.appendChild(x);
  P.appendChild(el('div', 'k', 'Highlighted in the graph'));
  if (m.type === 'tag') {
    var t = D.tags[m.i];
    P.appendChild(el('h1', null, t.question || t.label));
    if (t.about) para(P, 'Marked: ' + t.about + '.');
    para(P, 'A box with a bar on top holds marked boxes or declarations further down.', 's');
    /* the places in three groups: steps and parts, declarations that the proof outline names, the rest */
    var groups = [['Steps and parts', [], 60], ['Referenced Lean declarations', [], 40], ['Other declarations', [], 12]];
    tagged(m.i).forEach(function (n) { groups[n.k === 'root' || n.k === 'stage' || n.k === 'step' ? 0 : (n.nd || n.k === 'claim') ? 1 : 2][1].push(n); });
    groups.forEach(function (g) {
      if (!g[1].length) return;
      head(P, g[0]);
      var ul = el('ul'), more = null;
      function add(from, to) {
        g[1].slice(from, to).forEach(function (n) {
          var li = el('li');
          li.appendChild(jump(n._i, n.k === 'root' ? 'The theorem' : named(n)));
          var where = placeOf(n);
          if (where && n.k !== 'stage') { li.appendChild(document.createTextNode(' ')); li.appendChild(el('small', null, where)); }
          ul.insertBefore(li, more);
        });
      }
      if (g[1].length > g[2]) {
        more = el('li');
        var all = el('a', null, 'show more'), shown = g[2];
        all.href = '#';
        all.addEventListener('click', function (ev) {
          ev.preventDefault();
          add(shown, Math.min(shown + MORE, g[1].length));
          shown += MORE;
          if (shown >= g[1].length) ul.removeChild(more);
        });
        more.appendChild(all); ul.appendChild(more);
      }
      add(0, g[2]);
      P.appendChild(ul);
    });
    return;
  }
  var label = (D.labels && D.labels.original) || 'original route (kept in the library)';
  P.appendChild(el('h1', null, m.r === 1 ? 'Where the Lean proof takes another route than the paper' : 'The ' + label));
  para(P, m.r === 1
    ? 'The places where the argument or the form of a statement is not the one of the paper, from the table of the differences of the proof outline.'
    : 'The route of the proof that the library started from, kept next to the default route.');
  if (m.r === 1 && D.route_intro) para(P, D.route_intro);
  D.differences.forEach(function (row) {
    if (m.r === 2 && !row.original) return;
    var box = el('div', 'row' + (m.r === 1 ? ' r1' : ''));
    box.appendChild(rich(row.title, el('h3')));
    box.appendChild(rich(m.r === 1 ? row.one.charAt(0).toUpperCase() + row.one.slice(1) + '.' : (row.original.words || ''), el('p')));
    /* where to look: the marked boxes of the row, or its steps where no box is marked */
    var links = el('p', 's'), all = m.r === 1 ? row.nodes : [row.original.node];
    function link(i, text) {
      if (i == null) return;
      if (links.childNodes.length) links.appendChild(document.createTextNode(' · '));
      links.appendChild(jump(i, text));
    }
    all.slice(0, 8).forEach(function (i) { if (i != null) link(i, shortName(N[i]) ? '`' + shortName(N[i]) + '`' : plain(N[i].t)); });
    if (all.length > 8) links.appendChild(document.createTextNode(' · and others'));
    if (!links.childNodes.length) row.stages.forEach(function (i) { link(i, null); });
    if (links.childNodes.length) box.appendChild(links);
    P.appendChild(box);
  });
}
/* The key for the active highlights. */
function caption() {
  var C = clear(dom.caption);
  function sw(cls) { C.appendChild(el('i', 'sw ' + cls)); }
  if (constantSteps.size) {
    C.appendChild(document.createTextNode('Highlighted boxes show where the bounds are used. Lines lead to later steps.'));
    return;
  }
  if (S.exp) {
    C.appendChild(rich('“' + S.exp.def.title + '” marks the proof steps affected by the selected case. Blue shows the assessed margin, from little ', el('span')));
    ['e1', 'e2', 'e3', 'e4', 'e5'].forEach(sw);
    C.appendChild(document.createTextNode(' to all; '));
    sw('ebad');
    C.appendChild(document.createTextNode(' estimate or hypothesis fails. A left bar carries the parent step’s assessment.'));
  }
}
/* --- the tour ------------------------------------------------------------------------------------------ */
function tourGo(k) {
  var T = D.tour;
  if (k < 0) return;
  if (k >= T.length) { tourEnd(); return; }
  S.tour = k;
  if (S.mode) setMode(S.mode);
  if (S.exp) closeExperiments();
  if (constantDockOpen()) document.dispatchEvent(new Event('bz-constant-close'));
  foldAll();
  var n = N[T[k].node], box = clear(dom.tour);
  if (k > 0) n._open = true;
  box.hidden = false;
  box.appendChild(el('div', 'k', 'The proof in ' + steps() + ' steps · ' + (k === 0 ? 'the theorem' : 'step ' + N[T[k].node].num + ' of ' + steps())));
  box.appendChild(rich(T[k].title, el('h2')));
  box.appendChild(rich(T[k].text, el('p')));
  var nav = el('div', 'nav');
  function button(text, label, go) { var b = el('button', 'btn', text); b.type = 'button'; b.setAttribute('aria-label', label); b.addEventListener('click', go); nav.appendChild(b); return b; }
  button('Back', 'Back', function () { tourGo(k - 1); }).disabled = k === 0;
  var next = button(k + 1 < T.length ? 'Next' : 'End', k + 1 < T.length ? 'Next' : 'End of the tour', function () { tourGo(k + 1); });
  button('Leave', 'Leave the tour', tourEnd);
  box.appendChild(nav);
  select(n._i);
  layout(k === 0 ? home : around(n, true));
  next.focus({ preventScroll: true });
}
function tourEnd() {
  if (S.tour < 0) return;
  S.tour = -1;
  dom.tour.hidden = true;
  dom.view.focus({ preventScroll: true });
}

/* --- the thought experiments ------------------------------------------------------------------------- */
var states = {
  unaffected: ['eok', 'Unaffected'], low: ['e1', 'Small margin used'], half: ['e2', 'About half the margin used'],
  high: ['e3', 'Most of the margin used'], full: ['e5', 'Margin used up'], broken: ['ebad', 'Estimate or hypothesis fails'],
  obstruction: ['eobs', 'Obstruction'], unknown: ['eunk', 'Unknown']
};
function experimentState(n) {
  var stage = stageOf(n);
  var name = n.k === 'root' ? 'theorem' : stage && stage._no;
  return S.exp && states[S.exp.stages[name]];
}
function paintOne(n) {
  var box = n._el;
  if (!box) return;
  box.classList.remove('eok', 'e1', 'e2', 'e3', 'e5', 'ebad', 'eobs', 'eunk', 'einh');
  box.querySelector('.em')?.remove();
  var state = experimentState(n);
  if (!state) return;
  box.classList.add(state[0]);
  if (n.k === 'stage' || n.k === 'root') box.appendChild(el('span', 'em', state[1]));
  else box.classList.add('einh');
}
function paintExperiment() { S.shown.forEach(paintOne); }
function setExperiment(def, choice) {
  S.exp = choice ? { def: def, stages: choice.stages } : null;
  dom.view.classList.toggle('ex', !!S.exp);
  paintExperiment();
  caption();
}
function openExperiments() {
  if (constantDockOpen()) document.dispatchEvent(new Event('bz-constant-close'));
  if (S.route === 'paper') setProofRoute('lean', false);
  if (S.mode) setMode(S.mode);
  var dock = dom.exp;
  dock.hidden = false;
  dom.panel.hidden = true;
  $('expbtn')?.setAttribute('aria-pressed', 'true');
  if (dock.childNodes.length) return;
  var title = el('h2', null, 'Thought experiments');
  var close = el('button', 'btn', 'Close');
  close.type = 'button';
  close.addEventListener('click', closeExperiments);
  title.appendChild(close);
  dock.appendChild(title);
  dock.appendChild(el('p', 'experiment-method', 'Choose a case to see the recorded effect on each proof step. The evidence labels distinguish Lean results on main, paper arguments, models, and open questions.'));
  var menu = el('select');
  menu.setAttribute('aria-label', 'Thought experiment');
  reading.experiments.forEach(function (experiment, i) {
    var option = el('option', null, experiment.title);
    option.value = i;
    menu.appendChild(option);
  });
  dock.appendChild(menu);
  var content = dock.appendChild(el('div', 'experiment-content'));
  function show() {
    var experiment = reading.experiments[Number(menu.value)];
    clear(content);
    addHtml(content, experiment.body);
    var cases = el('div', 'experiment-cases');
    var evidence = el('div', 'experiment-evidence');
    var buttons = experiment.choices.map(function (choice) {
      var button = el('button', 'btn');
      button.type = 'button';
      button.setAttribute('aria-pressed', 'false');
      addHtml(button, choice.label);
      button.addEventListener('click', function () {
        buttons.forEach(function (b) { b.setAttribute('aria-pressed', String(b === button)); });
        setExperiment(experiment, choice);
        addHtml(clear(evidence), choice.evidence);
      });
      cases.appendChild(button);
      return button;
    });
    var reset = el('button', 'btn', 'Clear case');
    reset.type = 'button';
    reset.addEventListener('click', function () {
      buttons.forEach(function (button) { button.setAttribute('aria-pressed', 'false'); });
      clear(evidence);
      setExperiment(experiment, null);
    });
    cases.appendChild(reset);
    var details = content.querySelector('.pg-more');
    if (details) details.before(cases, evidence); else content.append(cases, evidence);
    setExperiment(experiment, null);
  }
  menu.addEventListener('change', show);
  show();
}
function closeExperiments() {
  dom.exp.hidden = true;
  clear(dom.exp);
  $('expbtn')?.setAttribute('aria-pressed', 'false');
  setExperiment(null, null);
  if (S.pan >= 0) showPanel(N[S.pan]);
}
function experimentNote(P, n) {
  var state = experimentState(n);
  if (state) P.appendChild(el('p', 'note', S.exp.def.title + ' · ' + state[1]));
}

function loadExt(done) {
  if (extData()) { done(); return; }
  load('data/' + S.id + '.ext.js', 'ext:' + S.id, done, function () { (extras[S.id] = extras[S.id] || {}).ext = { names: [], by: {}, doc: {} }; done(); });
}

/* --- start ------------------------------------------------------------------------------------------- */
function message(text) { dom.msg.hidden = false; dom.msg.textContent = text; }
function stepForAnchor(anchor) {
  if (anchor === 'root') return N[0];
  if (!anchor.startsWith('step-')) return null;
  return N[0].c.map(node).find(function (n) { return n._no === anchor.slice(5); });
}

function revealStep(anchor) {
  var target = anchor.startsWith('#') && stepForAnchor(anchor.slice(1));
  if (target) reveal(target._i);
  return Boolean(target);
}

function constantDockOpen() {
  var dock = $('cw-dock');
  return dock && !dock.hidden;
}

function notifyConstantSelection(n) {
  var stage = stageOf(n);
  var anchor = n.k === 'root' ? 'root' : stage ? 'step-' + stage._no : '';
  document.dispatchEvent(new CustomEvent('bz-constant-selection', {detail: anchor}));
}

function paintConstant(n) {
  var box = n._el, mark = constantSteps.get(n._i);
  if (!box) return;
  if (mark) box.dataset.constantState = mark.state;
  else delete box.dataset.constantState;
  var sameStatus = mark?.items.filter(function (item) { return item.state === mark.state; }) || [];
  box.classList.toggle('cw-proof-file', sameStatus.length > 0 && sameStatus.every(function (item) { return !item.exact; }));
  var badge = box.querySelector('.cw-proof-badge');
  if (!mark) { if (badge) badge.remove(); return; }
  if (!badge) badge = box.appendChild(el('span', 'cw-proof-badge'));
  badge.textContent = mark.state === 'dependent' ? 'Uses a marked step'
    : mark.items.find(function (item) { return item.state === mark.state; }).label;
}

function fitConstantSteps(anchor) {
  var marked = S.shown.filter(function (node) { return constantSteps.has(node._i); });
  if (S.allOpen && marked.length) {
    var affected = marked.find(function (node) { return constantSteps.get(node._i).state === 'failed'; })
      || marked.find(function (node) { return constantSteps.get(node._i).state === 'changed'; })
      || marked.find(function (node) { return constantSteps.get(node._i).state === 'input'; });
    return expandedView(anchor || affected || marked[0]);
  }
  return marked.length ? viewOf(marked, 'all', null) : home();
}

function applyConstantImpact() {
  if (!N[0]) return;
  constantSteps.clear();
  constantLinks.clear();
  var rank = { input: 0, changed: 1, failed: 2 };
  for (const item of constantMatches || []) {
    var step = stepForAnchor(item.step);
    if (!step) continue;
    var mark = constantSteps.get(step._i);
    if (!mark) {
      mark = {state: item.state, items: []};
      constantSteps.set(step._i, mark);
    }
    mark.items.push(item);
    if (rank[item.state] > rank[mark.state]) mark.state = item.state;
  }
  if (D.links) {                         // follow measured uses from each marked dependency toward its users
    var queue = [...constantSteps.keys()];
    for (const dependency of queue) {
      for (const link of S.links) {
        if (link.b !== dependency) continue;
        constantLinks.add(link);
        if (constantSteps.has(link.a)) continue;
        constantSteps.set(link.a, {state: 'dependent', items: []});
        queue.push(link.a);
      }
    }
  }
  S.shown.forEach(paintConstant);
  markLinks();
  caption();
  if (constantSteps.size) viewTo(fitConstantSteps(), 250);
  var steps = Array.from(constantSteps, function ([index, mark]) {
    var step = N[index];
    return {anchor: index === 0 ? 'root' : 'step-' + step._no,
      title: index === 0 ? 'Main theorem' : (step.bg ? 'Background ' : 'Step ') + step._no + ' · ' + plain(titleOf(step)),
      state: mark.state, items: mark.items};
  });
  document.dispatchEvent(new CustomEvent('bz-constant-steps', {detail: steps}));
  if (S.pan >= 0 && constantDockOpen()) notifyConstantSelection(N[S.pan]);
}

function openConstantProof() {
  if (!N[0]) return;
  if (S.exp || !dom.exp.hidden) closeExperiments();
  if (S.mode) setMode(S.mode);
  if (S.route === 'paper') setProofRoute('lean', false);
  dom.panel.hidden = true;
}

document.addEventListener('bz-constant-open', openConstantProof);
document.addEventListener('bz-constant-impact', function (event) {
  constantMatches = event.detail;
  applyConstantImpact();
  if (!constantMatches && N[0] && S.pan >= 0 && dom.exp.hidden) showPanel(N[S.pan]);
});

document.addEventListener('bz-constant-proof-step', function (event) {
  var anchor = '#' + event.detail;
  if (N && N[0] && revealStep(anchor)) history.replaceState(null, '', anchor);
});

function begin() {
  prepare(store[S.id]);
  dom.view.dataset.route = S.route;
  document.title = plain(D.title) + ' · proof graph · BlowupZoo';
  dom.msg.hidden = true;
  dom.tourbtn.title = 'Walk through the proof in ' + steps() + ' steps';
  N[0]._open = true;
  makeLinks();
  buildChips(); caption();
  layout(null);
  S.view = home(); applyView();
  var at = /[#&]at=([^&]*)/.exec(location.hash);
  if (at) {
    var key = at[1], n;
    try { key = decodeURIComponent(key); } catch (e) { /* an address that is not well formed: taken as it is */ }
    n = byKey[key] || byName[key];
    if (n) {
      if (n.k !== 'root' && n.k !== 'stage') setProofRoute('lean', false);
      reveal(n._i);
    }
  } else {
    revealStep(location.hash);
  }
  if (constantDockOpen()) {
    openConstantProof();
    applyConstantImpact();
  }
  if (window.ResizeObserver) {
    var w0 = dom.view.clientWidth, h0 = dom.view.clientHeight, small = narrow();
    new ResizeObserver(function () {
      var w = dom.view.clientWidth, h = dom.view.clientHeight;
      if (w === w0 && h === h0) return;
      w0 = w; h0 = h;
      if (narrow() !== small) { small = narrow(); layout(home); }         // the boxes have another width
      else if (constantSteps.size) viewTo(fitConstantSteps(), 200);
      else if (A && A.to) { if (A.viewFor) A.to = A.viewFor(); }       // a view on its way: its end for the new size
      else if (S.sel >= 0 && node(S.sel)._cx != null) { var s = node(S.sel); viewTo(viewOf([s].concat(s._open ? kids(s) : []), false, s), 200); }
      else if (S.sel < 0 && S.shown.length <= 14) viewTo(home(), 200);
    }).observe(dom.view);
  }
}
function start() {
  ['view', 'world', 'edges', 'panel', 'chips', 'caption', 'tour', 'exp', 'msg', 'q', 'results', 'proof', 'tourbtn'].forEach(function (id) { dom[id] = $(id); });
  var svg = 'http://www.w3.org/2000/svg';
  dom.frames = dom.edges.appendChild(document.createElementNS(svg, 'path'));
  dom.frames.setAttribute('class', 'frames');
  dom.path = dom.edges.appendChild(document.createElementNS(svg, 'path'));
  dom.links = dom.edges.appendChild(document.createElementNS(svg, 'g'));
  dom.tip = dom.view.appendChild(el('div', 'tip'));
  dom.tip.hidden = true;
  var proofs = PG.proofs || [], want = null;
  try { want = new URLSearchParams(location.search).get('proof'); } catch (e) { want = null; }
  S.id = document.body.dataset.proof || want || (proofs[0] && proofs[0].id) || 'openai-navier-stokes';
  proofs.forEach(function (p) { var o = el('option', null, p.title); o.value = p.id; dom.proof.appendChild(o); });
  if (!proofs.length) dom.proof.hidden = true;
  dom.proof.value = S.id;
  dom.proof.addEventListener('change', function () { location.href = '../' + encodeURIComponent(dom.proof.value) + '/index.html'; });
  load('data/' + S.id + '.js', 'data:' + S.id, function () { faces(begin); }, function () { message('The data of this proof are not in the folder: data/' + S.id + '.js'); });

  dom.view.addEventListener('pointerdown', onDown);
  dom.view.addEventListener('pointermove', onMove);
  dom.view.addEventListener('pointerup', onUp);
  dom.view.addEventListener('pointercancel', onUp);
  dom.view.addEventListener('wheel', onWheel, { passive: false });
  dom.view.addEventListener('keydown', onKey);
  $('zin').addEventListener('click', function () { zoomAt(dom.view.clientWidth / 2, dom.view.clientHeight / 2, 1.3); });
  $('zout').addEventListener('click', function () { zoomAt(dom.view.clientWidth / 2, dom.view.clientHeight / 2, 1 / 1.3); });
  $('zfit').addEventListener('click', function () { viewTo(fitAll()); });
  $('zexpand').addEventListener('click', function () {
    if (!D) return;
    S.allOpen = true;
    routeOpened.clear();
    openBranches(N[0]);
    var stage = S.pan >= 0 && stageOf(N[S.pan]);
    layout(function () { return expandedView(stage || N[0]); });
  });
  $('zfold').addEventListener('click', function () { if (!D) return; foldAll(); dom.panel.hidden = true; select(-1); layout(home); });
  dom.tourbtn.addEventListener('click', function () { if (D) tourGo(0); });
  dom.q.addEventListener('input', showHits);
  dom.q.addEventListener('focus', function () { if (dom.q.value.trim()) showHits(); });
  dom.q.addEventListener('blur', function () { setTimeout(closeHits, 120); });
  dom.q.addEventListener('keydown', function (ev) {
    if (ev.key === 'ArrowDown') { hit = Math.min(hits.length - 1, hit + 1); markHit(); ev.preventDefault(); }
    else if (ev.key === 'ArrowUp') { hit = Math.max(0, hit - 1); markHit(); ev.preventDefault(); }
    else if (ev.key === 'Enter') { goHit(hit); ev.preventDefault(); }
    else if (ev.key === 'Escape') { if (dom.results.hidden) { dom.q.value = ''; dom.view.focus({ preventScroll: true }); } closeHits(); ev.stopPropagation(); }
  });
  document.addEventListener('keydown', function (ev) {
    if (ev.target.closest?.('#cw-dialog, #cw-dock') && ev.key !== 'Escape') return;
    var typing = /^(INPUT|SELECT|TEXTAREA)$/.test(ev.target.tagName);
    if (ev.key === '/' && !typing) { dom.q.focus(); dom.q.select(); ev.preventDefault(); return; }
    if (ev.key !== 'Escape' || typing) return;
    if (S.tour >= 0) tourEnd();
    else if (constantDockOpen()) document.dispatchEvent(new Event('bz-constant-close'));
    else if (!dom.exp.hidden) closeExperiments();
    else if (S.mode) setMode(S.mode);
    else if (!dom.panel.hidden) { dom.panel.hidden = true; select(-1); }
  });
  /* a face that arrives later changes the height of a box: measure again */
  if (document.fonts && document.fonts.addEventListener) {
    document.fonts.addEventListener('loadingdone', function () {
      if (!D || !S.shown.length) return;
      var a;
      for (a = 0; a < N.length; a++) if (N[a]._el) N[a]._h = 0;
      layout(null);
    });
  }
}
/* the faces of the text and of the formulas, before the first box is measured */
function faces(done) {
  var wanted = ['15px "STIX Two Text"', 'italic 15px "STIX Two Text"', '600 15px "STIX Two Text"', '700 15px "STIX Two Text"',
    '15px KaTeX_Main', 'italic 15px KaTeX_Main', 'bold 15px KaTeX_Main', 'italic 15px KaTeX_Math', '15px KaTeX_AMS',
    '15px KaTeX_Caligraphic', '15px KaTeX_Size1', '15px KaTeX_Size2'];
  if (!document.fonts || !document.fonts.load) { done(); return; }
  Promise.all(wanted.map(function (f) { return document.fonts.load(f).then(null, function () { return null; }); })).then(done, done);
}
if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', start); else start();
})();
