/* The overview counts the same catalogue relations that the individual result map displays. */
window.zooFamilyOverview = function (overview, nodes, edges, families, groups) {
  'use strict';
  const chart = overview.querySelector('.zoo-arcs');
  const types = overview.querySelector('.zoo-types');
  const reader = overview.querySelector('.zoo-pair-reader');
  const order = Object.keys(families);
  const counts = new Map(order.map(id => [id, 0]));
  const pairs = new Map(order.map(id => [id, new Map()]));
  const links = new Map();
  const paths = [];
  const names = Object.fromEntries(order.map(id => [id, groups[id].label]));
  names.wave = 'Waves and dispersion';
  names.parabolic = 'Parabolic equations';
  let pinned = [];
  for (const node of Object.values(nodes)) counts.set(node.family, counts.get(node.family) + 1);
  for (const edge of edges) {
    const a = nodes[edge.tail].family, b = nodes[edge.head].family;
    let pair = pairs.get(a).get(b);
    if (!pair) {
      pair = [];
      pairs.get(a).set(b, pair);
      pairs.get(b).set(a, pair);
    }
    pair.push(edge);
  }

  function add(parent, tag, text, href) {
    const item = document.createElement(tag);
    item.textContent = text;
    if (href) item.href = href;
    parent.append(item);
    return item;
  }
  function resultLink(parent, id) {
    const link = add(parent, 'a', '', '#zoo-' + id);
    link.dataset.result = id;
    link.innerHTML = nodes[id].title;
  }
  function vector(tag, attrs, parent) {
    const item = document.createElementNS('http://www.w3.org/2000/svg', tag);
    for (const [key, value] of Object.entries(attrs)) item.setAttribute(key, value);
    parent.append(item);
    return item;
  }
  function emphasize(ids) {
    for (const { a, b, link } of paths) {
      const on = ids.length && ids.every(id => id === a || id === b);
      link.classList.toggle('featured', Boolean(on));
      link.classList.toggle('muted', Boolean(ids.length && !on));
    }
    for (const [id, row] of links) row.classList.toggle('featured', ids.includes(id));
  }
  function hover(el, ids) {
    el.addEventListener('pointerenter', () => emphasize(ids));
    el.addEventListener('pointerleave', () => emphasize(pinned));
    el.addEventListener('focus', () => emphasize(ids));
    el.addEventListener('blur', () => emphasize(pinned));
  }
  types.querySelector('details').open = window.matchMedia('(min-width: 781px)').matches;
  for (const link of types.querySelectorAll('a')) link.dataset.result = link.hash.slice(5);
  const height = order.length * 48;
  const diagram = vector('svg', { viewBox: '0 0 210 ' + height, preserveAspectRatio: 'none',
    role: 'group', 'aria-label': 'Connections between equation families' }, chart);
  for (const [i, a] of order.entries()) {
    for (const [j, b] of order.entries()) {
      const pair = pairs.get(a).get(b);
      if (j <= i || !pair) continue;
      const y = i * 48 + 24, end = j * 48 + 24;
      const reach = (j - i) * 24 + 7;
      const d = 'M 4 ' + y + ' C ' + reach + ' ' + y + ' ' + reach + ' ' + end + ' 4 ' + end;
      const title = names[a] + ' and ' + names[b] + ' · ' + pair.length + ' connections';
      const link = vector('a', { href: '#zoo-links/' + a + '/' + b, 'aria-label': title,
        tabindex: -1, class: 'zoo-arc' }, diagram);
      vector('title', {}, link).textContent = title;
      vector('path', { d, class: 'arc-hit' }, link);
      vector('path', { d, class: 'arc-line', 'stroke-width': .65 + Math.sqrt(pair.length) * .65 }, link);
      paths.push({ a, b, link });
      hover(link, [a, b]);
    }
  }
  for (const id of order) {
    const link = add(chart, 'a', '', '#zoo-links/' + id);
    link.className = 'zoo-family-row';
    add(link, 'span', names[id]);
    add(link, 'small', counts.get(id).toLocaleString());
    link.setAttribute('aria-label', families[id] + ', ' + counts.get(id) + ' results');
    links.set(id, link);
    hover(link, [id]);
  }
  function showPair(records) {
    const list = add(reader, 'ol', '');
    list.className = 'zoo-pair-records';
    const more = add(reader, 'button', 'Show more connections');
    more.type = 'button';
    let start = 0;
    function append() {
      const end = Math.min(start + 10, records.length);
      for (const edge of records.slice(start, end)) {
        const item = add(list, 'li', '');
        resultLink(item, edge.tail);
        add(item, 'small', edge.labels[0]);
        resultLink(item, edge.head);
        const details = add(item, 'details', '');
        add(details, 'summary', 'Why connected?');
        add(details, 'p', '').innerHTML = edge.reason;
      }
      start = end;
      more.hidden = end === records.length;
    }
    more.addEventListener('click', append);
    append();
  }
  return function render(id) {
    const [key, a, b] = id.split('/');
    pinned = key === 'links' && pairs.has(a) ? [a] : [];
    if (pinned.length && pairs.get(a).has(b) && a !== b) pinned.push(b);
    emphasize(pinned);
    for (const [family, link] of links) {
      if (pinned.includes(family)) link.setAttribute('aria-current', 'true');
      else link.removeAttribute('aria-current');
    }
    types.hidden = pinned.length > 0;
    reader.hidden = !types.hidden;
    reader.replaceChildren();
    if (reader.hidden) return;
    const records = pairs.get(a).get(b);
    add(reader, 'a', records ? '← ' + names[a] : '← Equation types', records ? '#zoo-links/' + a : '#zoo-explorer');
    if (records) {
      add(reader, 'h2', a === b ? names[a] : names[a] + ' & ' + names[b]);
      add(reader, 'p', records.length + (records.length === 1 ? ' recorded connection' : ' recorded connections'));
      showPair(records);
    } else {
      add(reader, 'h2', names[a]);
      add(reader, 'a', 'View ' + counts.get(a) + ' results on the map', '#zoo-family-' + a).dataset.family = a;
      add(reader, 'h3', 'Recorded connections');
      const list = add(reader, 'ul', '');
      list.className = 'zoo-pair-list';
      for (const [other, entries] of [...pairs.get(a)].sort((x,y) => y[1].length - x[1].length)) {
        const link = add(add(list, 'li', ''), 'a', '', '#zoo-links/' + a + '/' + other);
        add(link, 'span', a === other ? 'Within this family' : names[other]);
        add(link, 'span', entries.length);
        link.setAttribute('aria-label', link.firstChild.textContent + ', ' + entries.length + ' connections');
      }
    }
    reader.scrollTop = 0;
    reader.focus({ preventScroll: true });
    if (window.matchMedia('(max-width: 780px)').matches) reader.scrollIntoView({ block: 'start' });
  };
};
