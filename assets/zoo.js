(() => {
  'use strict';
  const explorer = document.getElementById('zoo-explorer');
  if (!explorer) return;
  const { nodes, edges, families, groups, size, outer } = JSON.parse(document.getElementById('zoo-data').textContent);
  const toolbar = explorer.querySelector('.zoo-toolbar');
  const mode = explorer.querySelector('.zoo-mode');
  const overview = explorer.querySelector('.zoo-overview');
  const stage = explorer.querySelector('.zoo-stage');
  const network = stage.parentElement;
  const focus = explorer.querySelector('.zoo-focus');
  const related = explorer.querySelector('.zoo-related');
  const panel = explorer.querySelector('.zoo-panel');
  const input = document.getElementById('zoo-search');
  const family = document.getElementById('zoo-family');
  const results = document.getElementById('zoo-results');
  const follows = document.getElementById('zoo-follows');
  const traceKey = document.getElementById('zoo-trace-key');
  const tracePrompt = document.getElementById('zoo-trace-prompt');
  let tracing = new URLSearchParams(location.search).get('follows') === '1';
  const showAll = document.getElementById('zoo-all');
  const toggleDetails = document.getElementById('zoo-details');
  const closeDetails = document.getElementById('zoo-close');
  const instructions = focus.innerHTML;
  const adjacency = new Map(Object.keys(nodes).map(id => [id, []]));
  const namespace = 'http://www.w3.org/2000/svg';
  const normalize = text => text.normalize('NFKD').toLowerCase().match(/[\p{L}\p{N}]+/gu) || [];
  const index = Object.values(nodes).map(node => [node, normalize(
    [node.plain, node.id, node.markerTitle, node.recordLabel, node.authors, node.source, node.formula, families[node.family]].join(' '))]);
  const markerId = id => nodes[id].marker || id;
  const markers = Object.values(nodes).filter(node => markerId(node.id) === node.id);
  const records = new Map(markers.map(node => [node.id, []]));
  for (const node of Object.values(nodes)) records.get(markerId(node.id)).push(node);
  for (const members of records.values()) members.sort((a, b) => a.recordOrder - b.recordOrder);
  const ladderNodes = markers.filter(node => node.level !== null);
  const relationLabel = {
    'extends': 'Extended by this result',
    'extended by': 'Extends this result',
    'generalizes': 'Special case of this result',
    'special case of': 'Generalizes this result',
    'model of': 'Equation modeled here',
    'has the model': 'Model of this equation',
    'uses the method of': 'Method used here',
    'its method is used by': 'Uses the method of this result',
    'contradicts a conjecture of': 'Conjecture contradicted here',
    'a conjecture of it is contradicted by': 'Counterexample to this conjecture',
    'answers': 'Question addressed here',
    'answered by': 'Addresses this question'
  };
  for (const edge of edges) {
    adjacency.get(edge.tail).push({ edge, other: edge.head, incoming: false });
    if (edge.head !== edge.tail) adjacency.get(edge.head).push({ edge, other: edge.tail, incoming: true });
  }

  function element(tag, cls, parent, words) {
    const el = document.createElement(tag);
    if (cls) el.className = cls;
    if (words) el.textContent = words;
    if (parent) parent.append(el);
    return el;
  }

  function svg(tag, attrs, parent) {
    const el = document.createElementNS(namespace, tag);
    for (const [name, value] of Object.entries(attrs)) el.setAttribute(name, value);
    if (parent) parent.append(el);
    return el;
  }

  function jump(parent, id) {
    const link = element('a', 'zoo-result', parent);
    link.href = '#zoo-' + id;
    link.dataset.result = id;
    link.innerHTML = nodes[id].title;
    return link;
  }

  const diagram = svg('svg', { class: 'zoo-diagram', role: 'group', 'aria-label': 'Circular map of the Zoo' }, stage);
  const defs = svg('defs', {}, diagram);
  for (const kind of ['models', 'uses', 'strengthens', 'answers', 'trace-follows']) {
    const marker = svg('marker', { id: 'zoo-arrow-' + kind, class: kind, viewBox: '0 0 12 12',
      refX: 11, refY: 6, markerWidth: 12, markerHeight: 12, markerUnits: 'userSpaceOnUse', orient: 'auto' }, defs);
    svg('path', { d: 'M0 0L12 6L0 12z' }, marker);
  }
  const revealClip = svg('clipPath', { id: 'zoo-link-reveal', clipPathUnits: 'userSpaceOnUse' }, defs);
  const revealCircle = svg('circle', { r: 0 }, revealClip);
  const ground = svg('g', { class: 'zoo-ground' }, diagram);
  svg('circle', { class: 'zoo-outer', cx: size / 2, cy: size / 2, r: outer }, ground);
  for (const [id, group] of Object.entries(groups)) {
    const link = svg('a', { class: 'zoo-group', href: 'family-' + id + '.html',
      'aria-label': families[id] }, ground);
    link.dataset.family = id;
    svg('circle', { cx: group.x, cy: group.y, r: group.r }, link);
    svg('text', { x: group.x, y: group.y - group.r + 32 }, link).textContent = group.label;
  }
  const background = svg('g', { class: 'zoo-background-arrows', 'aria-hidden': 'true' }, diagram);
  const marks = svg('g', {}, diagram);
  const arrows = svg('g', { class: 'zoo-active-arrows', 'aria-hidden': 'true' }, diagram);
  const badges = svg('g', { class: 'zoo-badges', 'aria-hidden': 'true' }, diagram);
  const marksById = new Map();
  for (const node of markers) {
    const numbered = node.level !== null;
    const title = node.markerTitle || node.plain;
    const label = numbered ? 'Level ' + node.level + ': ' + title : title;
    const link = svg('a', { id: 'zoo-' + node.id, class: 'zoo-dot ' + node.standing, href: '#zoo-' + node.id,
      tabindex: numbered ? 0 : -1, 'aria-label': label }, marks);
    link.dataset.result = node.id;
    svg('title', {}, link).textContent = label;
    svg('circle', { cx: node.x, cy: node.y, r: node.r }, link);
    if (numbered) svg('text', { class: 'zoo-level', x: node.x, y: node.y, dy: '.35em',
      'aria-hidden': 'true' }, link).textContent = node.level;
    for (const record of records.get(node.id)) marksById.set(record.id, link);
  }

  let current = '';
  let hits = [];
  let view = { x: 0, y: 0, width: size };
  let beforeTrace = null;
  let flight = 0;
  const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)');
  let drag = null;
  let moved = false;

  function curve(edge, visible) {
    const a = nodes[edge.tail], b = nodes[edge.head];
    const dx = b.x - a.x, dy = b.y - a.y, distance = Math.hypot(dx, dy);
    if (!distance) return '';
    const ux = dx / distance, uy = dy / distance;
    const gap = visible ? Math.max(0, Math.min(2.5, (distance - a.r - b.r) / 4)) : 0;
    const x = a.x + ux * (a.r + gap), y = a.y + uy * (a.r + gap);
    const endX = b.x - ux * (b.r + gap), endY = b.y - uy * (b.r + gap);
    const bend = Math.min(18, distance * .095);
    return 'M' + x + ' ' + y + 'Q' + ((x + endX) / 2 - uy * bend) + ' '
      + ((y + endY) / 2 + ux * bend) + ' ' + endX + ' ' + endY;
  }

  function arrow(edge, layer) {
    const active = layer === arrows;
    const attrs = { class: 'zoo-arrow ' + (edge.kind || 'related'), d: curve(edge, active) };
    if (active && edge.kind) attrs['marker-end'] = 'url(#zoo-arrow-' + edge.kind + ')';
    return svg('path', attrs, layer);
  }

  function setView(x, y, width) {
    width = Math.max(100, Math.min(size, width));
    view = { x: Math.max(0, Math.min(size - width, x)), y: Math.max(0, Math.min(size - width, y)), width };
    diagram.setAttribute('viewBox', [view.x, view.y, view.width, view.width].join(' '));
    badges.style.setProperty('--zoo-badge-scale', Math.max(.45, view.width / size));
    stage.classList.toggle('is-zoomed', view.width < size);
    document.getElementById('zoo-minus').disabled = width === size;
    document.getElementById('zoo-plus').disabled = width === 100;
  }

  function stopFlight() {
    if (!flight) return;
    cancelAnimationFrame(flight);
    flight = 0;
    arrows.removeAttribute('clip-path');
    badges.removeAttribute('clip-path');
    network.classList.remove('is-flying');
  }

  function flyTo(x, y, width, animate, origin, radius) {
    stopFlight();
    if (!animate || reducedMotion.matches) {
      setView(x, y, width);
      setDetails(true, animate);
      return;
    }
    setDetails(true);
    const start = view;
    const started = performance.now();
    const travel = 480, reveal = origin ? 320 : 0;
    if (origin) {
      revealCircle.setAttribute('cx', origin.x);
      revealCircle.setAttribute('cy', origin.y);
      revealCircle.setAttribute('r', 0);
      for (const layer of [arrows, badges]) layer.setAttribute('clip-path', 'url(#zoo-link-reveal)');
    }
    network.classList.add('is-flying');
    const bounds = stage.getBoundingClientRect();
    if (bounds.bottom <= 0 || bounds.top >= innerHeight) {
      stage.scrollIntoView({ block: 'nearest' });
    }
    function tick(now) {
      const elapsed = Math.max(0, now - started);
      const t = Math.min(1, elapsed / travel);
      const ease = t * t * (3 - 2 * t);
      setView(start.x + (x - start.x) * ease, start.y + (y - start.y) * ease,
              start.width + (width - start.width) * ease);
      if (origin && elapsed >= travel) {
        revealCircle.setAttribute('r', radius * Math.min(1, (elapsed - travel) / reveal));
      }
      if (elapsed < travel + reveal && !reducedMotion.matches) {
        flight = requestAnimationFrame(tick);
      } else {
        setView(x, y, width);
        stopFlight();
        setDetails(true, true);
      }
    }
    flight = requestAnimationFrame(tick);
  }

  function frameResult(id, animate) {
    const node = nodes[id];
    const points = [node, ...Array.from(marks.querySelectorAll('.is-neighbor,[data-trace]'),
                                        mark => nodes[mark.dataset.result])];
    const xs = points.map(n => n.x), ys = points.map(n => n.y);
    const left = Math.min(...xs), right = Math.max(...xs);
    const top = Math.min(...ys), bottom = Math.max(...ys);
    const width = Math.min(size, Math.max(180, right - left + 80, bottom - top + 80));
    const radius = Math.max(...points.map(p => Math.hypot(p.x - node.x, p.y - node.y) + p.r)) + 40;
    flyTo((left + right - width) / 2, (top + bottom - width) / 2, width, animate, node, radius);
  }

  function zoom(factor, point) {
    stopFlight();
    const width = Math.max(100, Math.min(size, view.width * factor));
    const { x, y } = point || { x: view.x + view.width / 2, y: view.y + view.width / 2 };
    const ratio = width / view.width;
    setView(x - (x - view.x) * ratio, y - (y - view.y) * ratio, width);
  }

  function mapPoint(event) {
    return new DOMPoint(event.clientX, event.clientY).matrixTransform(diagram.getScreenCTM().inverse());
  }

  function fitHeight() {
    const top = network.getBoundingClientRect().top + window.scrollY;
    network.style.setProperty('--zoo-available', Math.floor(innerHeight - top - 12) + 'px');
  }

  function numbering(neighbors, selected) {
    const used = [];
    const numbers = new Map();
    const targets = [selected, ...neighbors.values()];
    const occupied = [...ladderNodes, ...targets.map(id => nodes[id])];
    targets.forEach((id, i) => {
      const node = nodes[id];
      if (!i && nodes[markerId(id)].level !== null) return;
      const letter = String.fromCharCode(64 + i);
      const radius = i ? 9 : 11;
      const positions = [[0,-1],[1,0],[0,1],[-1,0],[1,-1],[-1,-1],[1,1],[-1,1]];
      const offset = node.r + radius + 3;
      const position = positions.map(([u,v]) => [node.x + offset*u,node.y + offset*v])
        .find(([x,y]) => Math.hypot(x-size/2,y-size/2)+radius < outer && used.every(
          ([u,v,r]) => Math.hypot(x-u,y-v) > radius+r+1) && occupied.every(target =>
          Math.hypot(x-target.x,y-target.y) > target.r+radius));
      if (!position) return;
      const [x,y] = position;
      used.push([x,y,radius]);
      if (i) numbers.set(markerId(id), letter);
      const badge = svg('a', { class: 'zoo-badge' + (i ? '' : ' is-current'), 'data-badge': id,
        href: '#zoo-' + id, tabindex: -1, 'aria-label': node.plain }, badges);
      badge.dataset.result = id;
      const rim = node.r / Math.hypot(x - node.x, y - node.y);
      svg('line', { x1: node.x + (x - node.x) * rim, y1: node.y + (y - node.y) * rim, x2: x, y2: y }, badge);
      const positionGroup = svg('g', { transform: 'translate(' + x + ' ' + y + ')' }, badge);
      const label = svg('g', { class: 'zoo-badge-label' }, positionGroup);
      svg('circle', { r: radius }, label);
      svg('text', { dy: '.34em' }, label).textContent = i ? letter : '•';
    });
    return numbers;
  }

  function connection(parent, item, number, visiblePath, caption) {
    const { edge, other, incoming } = item;
    const card = element('article', caption ? 'zoo-neighbor' : 'zoo-neighbor ' + (edge.kind || 'related'), parent);
    const label = edge.labels[incoming ? 1 : 0];
    element('div', 'zoo-relation-label', card, caption || relationLabel[label] || label);
    const title = element('div', 'zoo-neighbor-title', card);
    if (number) element('span', 'zoo-number', title, String(number));
    const link = jump(title, other);
    const why = element('details', 'zoo-reason', card);
    element('summary', '', why, 'Why connected?');
    element('p', '', why).innerHTML = edge.reason;
    function highlight(on) {
      if (!visiblePath) return;
      marksById.get(other).classList.toggle('is-traced', on);
      visiblePath.classList.toggle('is-highlighted', on);
      diagram.classList.toggle('is-tracing', on);
    }
    card.addEventListener('pointerenter', () => highlight(true));
    card.addEventListener('pointerleave', () => { if (!card.contains(document.activeElement)) highlight(false); });
    link.addEventListener('focus', () => highlight(true));
    link.addEventListener('blur', () => { if (!card.matches(':hover')) highlight(false); });
  }

  function select(key, refresh = false) {
    if (!refresh && key === current) return false;
    stopFlight();
    current = key;
    tracePrompt.textContent = 'Select a result to trace its connections.';
    marks.querySelectorAll('[data-target-record]').forEach(mark => delete mark.dataset.targetRecord);
    marks.querySelectorAll('[data-trace]').forEach(mark => delete mark.dataset.trace);
    marks.querySelectorAll('.is-current,.is-neighbor,.is-traced').forEach(el =>
      el.classList.remove('is-current', 'is-neighbor', 'is-traced'));
    diagram.classList.remove('is-tracing');
    focus.replaceChildren();
    related.replaceChildren();
    arrows.replaceChildren();
    badges.replaceChildren();
    panel.scrollTop = 0;
    return true;
  }

  function showConsequences(id) {
    // Only an explicit implication can serve as a premise for the next step.
    // Answering a question or refuting a conjecture ends that branch.
    const queue = [id], reached = new Set(queue), drawn = new Set();
    const rows = { follows: [], research: [], context: [] };
    for (let i = 0; i < queue.length; i++) {
      const from = queue[i];
      for (const item of adjacency.get(from)) {
        const { edge, other, incoming } = item;
        if (drawn.has(edge)) continue;
        const label = edge.labels[incoming ? 1 : 0];
        const implication = edge.conclusion === other;
        const answer = label === 'answers' || label === 'contradicts a conjecture of';
        if (i && !implication && !answer) continue;
        drawn.add(edge);
        let kind = edge.kind ? 'research' : 'context';
        let caption = relationLabel[label] || 'See also';
        if (implication || answer) {
          kind = 'follows';
          if (implication) caption = 'The stated conclusion follows';
          if (label === 'contradicts a conjecture of') caption = 'Refutes a conjecture discussed in this entry';
          if (implication && !reached.has(other)) {
            reached.add(other);
            queue.push(other);
          }
          if (i) caption += ' via ' + nodes[from].plain;
        } else if (edge.conclusion === from) {
          caption = 'This stronger result implies the selected theorem';
        }
        rows[kind].push({ item, caption, from });
      }
    }
    tracePrompt.textContent = 'Assume the selected result holds under its stated hypotheses.';
    const headings = { follows: 'What follows', research: 'Related arguments', context: 'Other connections' };
    for (const [kind, entries] of Object.entries(rows)) {
      if (!entries.length && kind !== 'follows') continue;
      const section = element('section', 'zoo-trace-section trace-' + kind, related);
      element('h3', '', section, headings[kind]);
      if (!entries.length) {
        element('p', '', section, 'The catalog records no downstream conclusion from this result.');
        continue;
      }
      for (const { item, caption, from } of entries) {
        const { edge, other } = item;
        // The question and its answer can occupy the same bubble. Their statements
        // stay distinct in the trace, even when there is no line to draw.
        if (markerId(from) === markerId(other)) {
          connection(section, item, null, null, caption);
          continue;
        }
        const mark = marksById.get(other);
        if (!mark.dataset.trace) {
          mark.dataset.trace = kind;
          mark.dataset.targetRecord = other;
        }
        const path = svg('path', { class: 'zoo-arrow trace-' + kind,
          d: curve({ tail: from, head: other }, true) }, arrows);
        if (kind === 'follows') path.setAttribute('marker-end', 'url(#zoo-arrow-trace-follows)');
        connection(section, item, null, path, caption);
      }
    }
  }

  function renderResult(id, refresh) {
    if (!select(id, refresh)) return;
    const node = nodes[id];
    const selected = marksById.get(id);
    selected.classList.add('is-current');
    selected.dataset.targetRecord = id;
    element('div', 'zoo-focus-family', focus, families[node.family]);
    const members = records.get(markerId(id));
    if (members.length > 1) {
      const nav = element('nav', 'zoo-records', focus);
      nav.setAttribute('aria-label', nodes[markerId(id)].markerTitle);
      for (const member of members) {
        const link = jump(nav, member.id);
        link.textContent = member.recordLabel;
        link.title = member.plain;
        if (member.id === id) link.setAttribute('aria-current', 'true');
      }
    }
    element('h2', '', focus).innerHTML = node.title;
    focus.insertAdjacentHTML('beforeend', node.equation);
    focus.insertAdjacentHTML('beforeend', node.status);
    const links = element('nav', 'zoo-focus-links', focus);
    links.setAttribute('aria-label', 'About this result');
    element('a', '', links, 'Read result').href = id + '.html';
    if (node.proof) element('a', '', links, 'Proof graph').href = node.proof;

    if (tracing) {
      if (node.traceNote) element('p', 'zoo-trace-note', focus).innerHTML = node.traceNote;
      if (node.needs) {
        const detail = element('details', 'zoo-lean-work', focus);
        element('summary', '', detail, 'Remaining Lean work');
        element('p', '', detail).innerHTML = node.needs;
      }
      showConsequences(id);
      return;
    }
    const items = adjacency.get(id);
    const neighbors = new Map();
    for (const { other } of items) {
      const marker = markerId(other);
      if (marker === markerId(id) || neighbors.has(marker)) continue;
      neighbors.set(marker, other);
      const mark = marksById.get(other);
      mark.classList.add('is-neighbor');
      mark.dataset.targetRecord = other;
    }
    const numbers = neighbors.size <= 18 ? numbering(neighbors, id) : new Map();
    if (items.length) {
      element('h3', '', related, 'Connections');
      const list = element('div', 'zoo-neighbors', related);
      for (const item of items) {
        const marker = markerId(item.other);
        const path = marker === markerId(id) ? null : arrow(item.edge, arrows);
        connection(list, item, numbers.get(marker), path);
      }
    } else {
      element('p', '', related, 'No connections are recorded for this result.');
    }
  }

  function renderFamily(id) {
    if (!select('family-' + id)) return;
    const members = Object.values(nodes).filter(node => node.family === id);
    const levels = members.filter(node => node.level !== null).sort((a, b) => Number(a.level) - Number(b.level));
    element('h2', '', focus, families[id]);
    element('p', 'zoo-family-description', focus).innerHTML = groups[id].description;
    const links = element('nav', 'zoo-focus-links', focus);
    links.setAttribute('aria-label', 'About this equation family');
    element('a', '', links, 'Browse all ' + members.length + ' results').href = 'family-' + id + '.html';
    if (levels.length) {
      element('h3', '', related, 'Ladder results');
      const list = element('ul', 'zoo-family-results', related);
      for (const node of levels) {
        const item = element('li', '', list);
        element('span', 'zoo-result-level', item, 'Level ' + node.level);
        jump(item, node.id);
      }
    }
  }

  function selectResult(id, reveal) {
    renderResult(id);
    frameResult(id, reveal);
  }

  function selectFamily(id, reveal) {
    const group = groups[id];
    const width = group.r * 2.35;
    renderFamily(id);
    flyTo(group.x - width / 2, group.y - width / 2, width, reveal);
  }

  const familiesView = window.zooFamilyOverview(overview, nodes, edges, families, groups);
  function graphMode(familyView) {
    overview.hidden = !familyView;
    traceKey.hidden = familyView || !tracing;
    diagram.classList.toggle('trace-mode', tracing);
    follows.setAttribute('aria-pressed', String(tracing));
    network.hidden = familyView;
    explorer.querySelector('.zoo-controls').hidden = familyView;
    const activeHash = familyView ? '#zoo-explorer' : '#zoo-results-map';
    for (const link of mode.children) {
      if (link.hash === activeHash) link.setAttribute('aria-current', 'page');
      else link.removeAttribute('aria-current');
    }
    if (!familyView) fitHeight();
  }

  function fromHash() {
    if (location.hash === '#map-view') {
      stopFlight();
      return;
    }
    const previous = tracing;
    tracing = new URLSearchParams(location.search).get('follows') === '1';
    const id = location.hash.startsWith('#zoo-') ? location.hash.slice(5) : '';
    const group = id.startsWith('family-') && id.slice(7);
    const familyView = id === 'explorer' || id.startsWith('links/');
    graphMode(familyView);
    if (familyView) familiesView(id);
    if (Object.hasOwn(nodes, id)) {
      if (previous !== tracing && current === id) renderResult(id, true);
      selectResult(id);
    }
    else if (group && Object.hasOwn(groups, group)) selectFamily(group);
    else {
      if (select('')) {
        focus.innerHTML = instructions;
        setView(0, 0, size);
      }
      setDetails(false);
    }
  }

  function go(id) {
    graphMode(false);
    const hash = '#zoo-' + id;
    if (location.hash !== hash) history.pushState(null, '', hash);
    results.hidden = true;
    const sameBubble = Object.hasOwn(nodes, current) && markerId(current) === markerId(id);
    selectResult(id, !sameBubble);
    if (sameBubble) focus.focus({ preventScroll: true });
  }

  function search() {
    const terms = normalize(input.value);
    results.replaceChildren();
    results.hidden = !terms.length && !family.value;
    if (results.hidden) return;
    hits = index.filter(([node, tokens]) => (!family.value || node.family === family.value) &&
      terms.every(term => tokens.some(token => token.startsWith(term)))).map(([node]) => node);
    hits.sort((a, b) => b.preferred - a.preferred || a.plain.localeCompare(b.plain));
    // Match all titles and authors, then offer each matching bubble once.
    const seen = new Set();
    hits = hits.filter(node => {
      const marker = markerId(node.id);
      if (seen.has(marker)) return false;
      seen.add(marker);
      return true;
    });
    const list = element('ul', '', results);
    for (const node of hits) {
      const li = element('li', '', list);
      jump(li, node.id);
      element('small', '', li, (node.level === null ? '' : 'Level ' + node.level + ' · ') + node.source);
    }
    if (!hits.length) element('p', '', results, 'No results match.');
  }

  explorer.addEventListener('click', event => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    if (event.detail && moved && stage.contains(event.target)) { event.preventDefault(); return; }
    const link = event.target.closest('a');
    if (link?.dataset.family) {
      event.preventDefault();
      graphMode(false);
      const id = link.dataset.family;
      const hash = '#zoo-family-' + id;
      if (location.hash !== hash) history.pushState(null, '', hash);
      selectFamily(id, true);
      return;
    }
    const id = link?.dataset.targetRecord || link?.dataset.result;
    if (!id || !Object.hasOwn(nodes, id)) {
      if (!link && !panel.hidden && stage.contains(event.target)) dismissDetails();
      return;
    }
    event.preventDefault();
    go(id);
  });
  input.addEventListener('input', search);
  input.addEventListener('focus', search);
  family.addEventListener('change', search);
  document.addEventListener('keydown', event => {
    if (!explorer.getClientRects().length) return;
    if (event.key === 'Escape' && !results.hidden) {
      input.focus();
      results.hidden = true;
    } else if (event.key === 'Escape' && !panel.hidden && !network.hidden) {
      event.preventDefault();
      dismissDetails();
    } else if (event.target === input && event.key === 'Enter' && !results.hidden && hits.length) {
      event.preventDefault();
      go(hits[0].id);
    }
  });
  document.addEventListener('pointerdown', event => {
    if (!event.target.closest('.zoo-picker')) results.hidden = true;
  });
  document.getElementById('zoo-plus').addEventListener('click', () => zoom(.72));
  document.getElementById('zoo-minus').addEventListener('click', () => zoom(1/.72));
  document.getElementById('zoo-fit').addEventListener('click', () => {
    stopFlight();
    setView(0, 0, size);
  });
  follows.addEventListener('click', () => {
    tracing = !tracing;
    if (tracing) beforeTrace = { id: current, ...view };
    const url = new URL(location.href);
    if (tracing) url.searchParams.set('follows', '1');
    else url.searchParams.delete('follows');
    history.replaceState(history.state, '', url);
    graphMode(false);
    if (Object.hasOwn(nodes, current)) {
      renderResult(current, true);
      if (tracing) frameResult(current, true);
      else if (beforeTrace?.id === current) setView(beforeTrace.x, beforeTrace.y, beforeTrace.width);
    }
  });
  showAll.addEventListener('click', () => {
    if (!background.hasChildNodes()) {
      for (const edge of edges) {
        if (markerId(edge.tail) !== markerId(edge.head)) arrow(edge, background);
      }
    }
    const on = background.classList.toggle('is-visible');
    showAll.setAttribute('aria-pressed', String(on));
  });
  function setDetails(open, reveal) {
    panel.hidden = !open;
    toggleDetails.setAttribute('aria-expanded', String(open));
    toggleDetails.textContent = open ? 'Hide details' : 'Show details';
    if (open && reveal) {
      focus.focus({ preventScroll: true });
      if (panel.getBoundingClientRect().top >= stage.getBoundingClientRect().bottom - 1) {
        (focus.querySelector('h2') || focus).scrollIntoView({ block: 'nearest' });
      }
    }
  }
  function dismissDetails() {
    background.classList.remove('is-visible');
    showAll.setAttribute('aria-pressed', 'false');
    if (current) history.replaceState(history.state, '', '#zoo-results-map');
    fromHash();
    beforeTrace = null;
    toggleDetails.focus({ preventScroll: true });
  }
  toggleDetails.addEventListener('click', () => {
    if (panel.hidden) setDetails(true);
    else dismissDetails();
  });
  closeDetails.addEventListener('click', dismissDetails);
  stage.addEventListener('wheel', event => {
    if (!event.ctrlKey && !event.metaKey) return;
    event.preventDefault();
    zoom(Math.exp(event.deltaY * .002), mapPoint(event));
  }, { passive: false });
  stage.addEventListener('pointerdown', event => {
    moved = false;
    if (view.width >= size || !event.isPrimary || event.button !== 0) return;
    drag = { id: event.pointerId, x: event.clientX, y: event.clientY };
  });
  stage.addEventListener('pointermove', event => {
    if (!drag || drag.id !== event.pointerId) return;
    const dx = event.clientX - drag.x, dy = event.clientY - drag.y;
    if (!moved && Math.abs(dx) + Math.abs(dy) < 5) return;
    moved = true;
    stopFlight();
    stage.setPointerCapture(event.pointerId);
    const scale = diagram.getScreenCTM().a;
    setView(view.x - dx / scale, view.y - dy / scale, view.width);
    drag.x = event.clientX;
    drag.y = event.clientY;
  });
  for (const event of ['pointerup', 'pointercancel', 'lostpointercapture']) {
    stage.addEventListener(event, () => { drag = null; });
  }
  window.addEventListener('hashchange', fromHash);
  mode.hidden = false;
  toolbar.hidden = false;
  stage.hidden = false;
  closeDetails.hidden = false;
  window.addEventListener('resize', fitHeight);
  if (typeof ResizeObserver === 'function') {
    const observer = new ResizeObserver(fitHeight);
    observer.observe(toolbar);
    observer.observe(document.querySelector('.site-head'));
  }
  fitHeight();
  setView(0, 0, size);
  fromHash();
})();
