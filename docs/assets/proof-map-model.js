/* Shared, DOM-free state for the progressively enhanced proof maps. */
(function (root) {
  'use strict';
  const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
  const normalize = text => String(text || '').normalize('NFKD').replace(/[\u0300-\u036f]/g, '').toLowerCase();
  const statements = node => node.declaration ? [{ declaration: node.declaration, statement: node.statement || '', url: node.url }]
    : (node.anchors || []);

  function create(data) {
    if (!data || !Array.isArray(data.nodes) || !data.nodes.length || !Array.isArray(data.edges) || !data.layout || !Array.isArray(data.views) || !data.views.length) {
      throw new Error('Invalid proof map');
    }
    const nodes = new Map(data.nodes.map(n => [n.id, n]));
    if (nodes.size !== data.nodes.length) throw new Error('Duplicate proof result');
    for (const n of data.nodes) {
      if (typeof n.id !== 'string' || !n.id || !data.statusTitles?.[n.status] ||
          !Number.isFinite(data.growth?.[n.id]) || data.growth[n.id] < 0 || data.growth[n.id] > 1 ||
          !(data.added?.[n.id] === null || Number.isFinite(data.added?.[n.id]))) throw new Error('Invalid proof result');
    }
    if (data.metricGroups) for (const group of data.metricGroups) {
      if (!group.nodes?.length || !group.nodes.every(id => nodes.has(id)) ||
          !(group.added === null || Number.isFinite(group.added)) ||
          !['modules', 'lines', 'declarations', 'certificates'].every(k => Number.isSafeInteger(group[k]) && group[k] >= 0)) {
        throw new Error('Invalid source counter group');
      }
    }
    const up = new Map(data.nodes.map(n => [n.id, new Set()]));
    const down = new Map(data.nodes.map(n => [n.id, new Set()]));
    for (const [a, b] of data.edges) {
      if (!nodes.has(a) || !nodes.has(b)) throw new Error('Unknown proof result');
      up.get(b).add(a); down.get(a).add(b);
    }
    for (const [view] of data.views) {
      for (const id of nodes.keys()) {
        const box = data.layout[view]?.[id];
        if (!box || box.length !== 4 || !box.every(Number.isFinite) || box.some(x => x < 0 || x > 1) || box[0] > box[2] || box[1] > box[3]) {
          throw new Error('Invalid precomputed position');
        }
      }
    }
    const index = data.nodes.map(node => {
      const head = normalize(node.title + ' ' + (node.declaration || ''));
      const text = normalize([head, node.description, ...statements(node).map(s => s.declaration + ' ' + s.statement)].join(' '));
      return { node, head, text, words: [...new Set(text.split(/[^\p{L}\p{N}_]+/u).filter(Boolean))] };
    });
    return { data, nodes, up, down, index, statuses: [...new Set(data.nodes.map(n => n.status))] };
  }

  function closure(id, adjacency) {
    const seen = new Set([id]), queue = [id];
    while (queue.length) for (const next of adjacency.get(queue.pop()) || []) {
      if (!seen.has(next)) { seen.add(next); queue.push(next); }
    }
    seen.delete(id); return seen;
  }

  function near(a, b, limit) {
    if (Math.abs(a.length - b.length) > limit) return false;
    let prev = Array.from({ length: b.length + 1 }, (_, i) => i);
    for (let i = 1; i <= a.length; i++) {
      const row = [i]; let min = i;
      for (let j = 1; j <= b.length; j++) {
        row[j] = Math.min(row[j - 1] + 1, prev[j] + 1, prev[j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1));
        min = Math.min(min, row[j]);
      }
      if (min > limit) return false;
      prev = row;
    }
    return prev[b.length] <= limit;
  }

  function search(model, query) {
    const words = normalize(query).trim().split(/\s+/).filter(Boolean);
    if (!words.length) return [];
    const results = [];
    for (const entry of model.index) {
      let score = 0, matches = true;
      for (const word of words) {
        if (entry.head.includes(word)) score += 6;
        else if (entry.text.includes(word)) score += 3;
        else if (word.length >= 4 && entry.words.some(w => near(word, w, word.length > 8 ? 2 : 1))) score += 1;
        else { matches = false; break; }
      }
      if (matches) results.push({ node: entry.node, score });
    }
    return results.sort((a, b) => b.score - a.score || a.node.title.localeCompare(b.node.title)).map(x => x.node);
  }

  function visible(model, filters, progress) {
    return new Set(model.data.nodes.filter(n => filters.has(n.status) && (model.data.growth[n.id] || 0) <= progress + 1e-6).map(n => n.id));
  }

  function counts(model, ids, progress = 1) {
    const results = [...ids].filter(id => model.nodes.get(id).status !== 'challenge').length;
    const uses = model.data.edges.filter(([a, b]) => ids.has(a) && ids.has(b)).length;
    const parts = new Set([...ids].map(id => model.nodes.get(id).stage)).size;
    const metrics = model.data.metricGroups;
    if (!metrics) return { results, uses, parts, source: null };
    const source = { declarations: 0, lines: 0, modules: 0, certificates: 0 };
    const known = model.data.nodes.map(n => model.data.growth[n.id] <= progress + 1e-6 ? model.data.added[n.id] : null).filter(Number.isFinite);
    const stamp = known.length ? Math.max(...known) : null;
    for (const group of metrics) if (group.nodes.some(id => ids.has(id)) &&
        (progress >= 1 || (stamp !== null && group.added !== null && group.added <= stamp))) {
      for (const k of Object.keys(source)) source[k] += group[k];
    }
    return { results, uses, parts, source };
  }

  function date(model, progress) {
    const shown = model.data.nodes.filter(n => model.data.growth[n.id] <= progress + 1e-6);
    shown.sort((a, b) => model.data.growth[b.id] - model.data.growth[a.id]);
    return shown.length ? model.data.added[shown[0].id] : null;
  }

  function encode(key, state) {
    const p = new URLSearchParams({ pm: key, view: state.view, filters: [...state.filters].sort().join(','),
      z: state.zoom.toFixed(4), x: state.x.toFixed(5), y: state.y.toFixed(5), t: state.progress.toFixed(5), speed: String(state.speed) });
    if (state.selected) p.set('node', state.selected);
    return '#' + p.toString();
  }

  function decode(hash, key, model) {
    const p = new URLSearchParams(hash.replace(/^#/, ''));
    if (p.get('pm') !== key) return null;
    const number = (k, fallback, a, b) => p.has(k) && Number.isFinite(Number(p.get(k))) ? clamp(Number(p.get(k)), a, b) : fallback;
    return {
      view: model.data.views.some(([v]) => v === p.get('view')) ? p.get('view') : 'parts',
      filters: p.has('filters') ? new Set(p.get('filters').split(',').filter(x => model.statuses.includes(x))) : new Set(model.statuses),
      selected: model.nodes.has(p.get('node')) ? p.get('node') : null,
      zoom: number('z', 1, .01, 4), x: number('x', .5, 0, 1), y: number('y', .5, 0, 1),
      progress: number('t', 1, 0, 1), speed: [1, 4, 16].includes(Number(p.get('speed'))) ? Number(p.get('speed')) : 1,
    };
  }

  const api = { clamp, normalize, statements, create, closure, search, visible, counts, date, encode, decode };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.ProofMapModel = api;
})(typeof globalThis !== 'undefined' ? globalThis : this);
