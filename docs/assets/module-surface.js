(() => {
  'use strict';
  const find = id => document.getElementById(id);
  const figure = find('lean-module-network');
  if (!figure) return;
  const viewTabs = [...figure.querySelectorAll('[data-module-view]')];
  function setView(view, focus = false) {
    viewTabs.forEach(tab => {
      const active = tab.dataset.moduleView === view;
      tab.setAttribute('aria-selected', String(active));
      tab.tabIndex = active ? 0 : -1;
      find(tab.getAttribute('aria-controls')).hidden = !active;
      if (active && focus) tab.focus();
    });
    window.dispatchEvent(new Event('resize'));
  }
  viewTabs.forEach((tab, index) => {
    tab.addEventListener('click', () => setView(tab.dataset.moduleView));
    tab.addEventListener('keydown', event => {
      let next;
      if (event.key === 'ArrowRight') next = (index + 1) % viewTabs.length;
      if (event.key === 'ArrowLeft') next = (index + viewTabs.length - 1) % viewTabs.length;
      if (event.key === 'Home') next = 0;
      if (event.key === 'End') next = viewTabs.length - 1;
      if (next !== undefined) { event.preventDefault(); setView(viewTabs[next].dataset.moduleView, true); }
    });
  });
  // Both figures remain visible without JavaScript and in print.
  if (viewTabs.length) setView('numerics');
  const numericalSteps = [...figure.querySelectorAll('[data-numerical-stage]')];
  function setStage(stage) {
    numericalSteps.forEach(button => button.setAttribute('aria-pressed', String(button.dataset.numericalStage === stage)));
    figure.querySelectorAll('[data-numerical-panel]').forEach(panel => { panel.hidden = panel.dataset.numericalPanel !== stage; });
  }
  numericalSteps.forEach(button => button.addEventListener('click', () => setStage(button.dataset.numericalStage)));
  setStage('0');

  async function initializeWitness() {
    const status = find('float-witness-status');
    try {
      const response = await fetch('assets/float-witness.json', { credentials: 'same-origin', mode: 'same-origin' });
      if (!response.ok) throw new Error('Stored values unavailable');
      const data = await response.json();
      const select = find('float-witness-node'), sweep = find('float-witness-sweep');
      select.replaceChildren();
      data.samples.forEach(sample => select.add(new Option(String(sample.index), String(sample.index))));
      select.value = String(data.primaryIndex);
      function showWord(sample, stage) {
        const word = BigInt('0x' + sample.binary64Hex);
        const bits = word.toString(2).padStart(64, '0');
        const exponent = Number((word >> 52n) & 2047n);
        if (exponent === 2047) throw new Error('Nonfinite witness');
        let numerator = (word & ((1n << 52n) - 1n)) + (exponent ? 1n << 52n : 0n);
        const power = (exponent ? exponent - 1023 : -1022) - 52;
        let denominator = 1n;
        if (power >= 0) numerator <<= BigInt(power);
        else denominator <<= BigInt(-power);
        if (numerator === 0n) denominator = 1n;
        else while (denominator > 1n && numerator % 2n === 0n) { numerator /= 2n; denominator /= 2n; }
        if ((word >> 63n) === 1n) numerator = -numerator;
        find('float-witness-sign').textContent = bits.slice(0, 1);
        find('float-witness-exponent').textContent = bits.slice(1, 12);
        find('float-witness-fraction').textContent = bits.slice(12).match(/.{1,4}/g).join(' ');
        find('float-witness-hex').textContent = '0x' + sample.binary64Hex;
        find('float-witness-decimal').textContent = sample.decimal;
        find('float-witness-rational').textContent = `${numerator} / ${denominator}`;
        const index = select.value;
        find('float-witness-position').textContent = `x = ${index}/800`;
        find('float-witness-sweep-value').textContent = `${stage} / 30`;
        status.textContent = `Node ${index}, sweep ${stage}, binary64 word ${sample.binary64Hex}.`;
      }
      function showSample() {
        const sample = data.samples.find(item => item.index === Number(select.value));
        find('float-witness-sweep-controls').hidden = sample.index !== data.primaryIndex;
        sweep.value = '30';
        showWord(sample, 30);
      }
      select.addEventListener('change', showSample);
      sweep.addEventListener('input', () => showWord(data.primaryStageHistory[Number(sweep.value)], Number(sweep.value)));
      const source = data.sources.find(item => item.role === 'values');
      if (source) find('float-witness-source').href = source.url;
      showSample();
      figure.dataset.witnessReady = 'true';
    } catch (error) {
      status.classList.remove('sr-only');
      status.textContent = 'The binary64 values could not be loaded. Their source record is linked below.';
    }
  }

  async function initialize() {
    const status = find('module-surface-status');
    try {
      const response = await fetch('assets/module-surface.json', { credentials: 'same-origin', mode: 'same-origin' });
      if (!response.ok) throw new Error('Source map unavailable');
      const data = await response.json();
      if (!data.nodes?.length || !data.results?.length || !data.memberships || !data.legend || !/^[a-f\d]{40}$/.test(data.sourceCommit)) throw new Error('Invalid source map');
      const svg = find('module-surface-svg');
      const choices = find('module-surface-results');
      const legend = find('module-surface-legend');
      const summary = find('module-surface-summary');
      const search = find('module-surface-search');
      const select = find('module-surface-select');
      const detail = find('module-surface-detail');
      const ns = 'http://www.w3.org/2000/svg';
      const integer = n => Number(n).toLocaleString('en-US');
      const colors = data.legend.map(item => item.color);
      const names = data.legend.map(item => item.title);
      let result = data.results[0], selected = null;
      const rects = [];
      const paperAnchors = { canonical: 'sec:theorem', 'forcing-combination': 'exact-forcing-closure', moments: 'signed-moment-proof', barrier: 'energy-barrier-proof' };
      function create(tag, text, parent, className) {
        const node = document.createElement(tag);
        if (text !== null) node.textContent = text;
        if (className) node.className = className;
        if (parent) parent.append(node);
        return node;
      }
      function link(text, href, parent) {
        const node = create('a', text, parent); node.href = href;
        if (href.startsWith('https://')) { node.target = '_blank'; node.rel = 'noreferrer'; }
        return node;
      }
      data.legend.forEach(item => {
        const span = create('span', item.title, legend); span.style.setProperty('--surface-color', item.color);
      });
      function showModule(index) {
        selected = index;
        rects.forEach((rect, i) => rect.classList.toggle('is-selected', i === index));
        const node = data.nodes[index];
        const role = data.memberships[result.id][index];
        detail.replaceChildren(); detail.hidden = false;
        create('h4', node.id.split('.').pop() + '.lean', detail);
        create('p', node.path, detail);
        create('p', `${integer(node.lines)} source lines · ${names[role]}`, detail);
        const links = create('div', null, detail, 'module-surface-links');
        link('Pinned Lean source ↗', node.url || `https://github.com/lean-dojo/LeanPDE/blob/${data.sourceCommit}/${node.path}`, links);
        const matching = data.results.find(item => item.module === node.id);
        if (matching && (matching.paperAnchor || paperAnchors[matching.id])) link('Proof in the paper', '#' + (matching.paperAnchor || paperAnchors[matching.id]), links);
        select.value = String(index);
      }
      function choose(item) {
        result = item;
        [...choices.children].forEach(button => button.setAttribute('aria-pressed', String(button.dataset.result === item.id)));
        const membership = data.memberships[item.id];
        if (membership.length !== data.nodes.length) throw new Error('Incomplete source map');
        rects.forEach((rect, i) => { rect.setAttribute('fill', colors[membership[i]]); rect.querySelector('title').textContent = `${data.nodes[i].path}\n${integer(data.nodes[i].lines)} lines · ${names[membership[i]]}`; });
        summary.replaceChildren();
        const p = create('p', null, summary);
        link(item.declaration, item.url, p);
        if (item.paperAnchor || paperAnchors[item.id]) {
          p.append(document.createTextNode(' · '));
          link('Proof', '#' + (item.paperAnchor || paperAnchors[item.id]), p);
        }
        const counts = item.counts;
        create('output', `${integer(counts.entry + counts.direct + counts.transitive)} / ${integer(data.nodes.length)} files`, summary);
        const stats = find('module-surface-stats'); stats.replaceChildren();
        [['entry', 'Result module'], ['direct', 'Direct imports'], ['transitive', 'Further imports']].forEach(([key, title]) => {
          const cell = create('div', null, stats);
          create('strong', integer(item.lines[key]), cell);
          create('span', title + ' · source lines', cell);
        });
        if (selected !== null) showModule(selected);
        status.textContent = `${item.title}: ${integer(counts.entry + counts.direct + counts.transitive)} files in its local import closure.`;
      }
      data.nodes.forEach((node, i) => {
        const rect = document.createElementNS(ns, 'rect');
        const [x, y, w, h] = node.rect;
        rect.setAttribute('x', x * 1000); rect.setAttribute('y', y * 620);
        rect.setAttribute('width', w * 1000); rect.setAttribute('height', h * 620);
        rect.dataset.index = i;
        rect.append(document.createElementNS(ns, 'title'));
        rect.addEventListener('click', () => showModule(i));
        svg.append(rect); rects.push(rect);
      });
      data.summary.categories.forEach(category => {
        const label = document.createElementNS(ns, 'text');
        label.setAttribute('x', category.rect[0] * 1000 + 4);
        label.setAttribute('y', category.rect[1] * 620 + 14);
        label.textContent = category.title;
        svg.append(label);
      });
      data.results.forEach(item => {
        const button = create('button', item.title, choices);
        button.type = 'button'; button.dataset.result = item.id;
        button.addEventListener('click', () => choose(item));
      });
      const sorted = data.nodes.map((node, index) => ({ node, index })).sort((a, b) => a.node.id.localeCompare(b.node.id));
      function filter() {
        const term = search.value.trim().toLowerCase();
        const matches = sorted.filter(({node}) => node.id.toLowerCase().includes(term));
        select.replaceChildren(new Option(term ? `${matches.length} matching files` : 'Choose a source file', ''));
        matches.forEach(({node, index}) => select.add(new Option(node.id, String(index))));
        rects.forEach((rect, i) => rect.classList.toggle('is-match', !!term && data.nodes[i].id.toLowerCase().includes(term)));
        if (selected !== null && matches.some(item => item.index === selected)) select.value = String(selected);
        status.textContent = `${matches.length} source files match.`;
      }
      search.addEventListener('input', filter);
      search.addEventListener('keydown', event => {
        if (event.key === 'Enter') {
          const first = [...select.options].find(option => option.value !== '');
          if (first) showModule(Number(first.value));
        }
      });
      select.addEventListener('change', () => { if (select.value !== '') showModule(Number(select.value)); });
      filter(); choose(result);
      figure.dataset.surfaceReady = 'true';
    } catch (error) {
      status.classList.remove('sr-only'); status.classList.add('module-surface-error');
      status.textContent = 'The interactive source map could not be loaded. The full-size SVG remains available below.';
    }
  }
  if ('IntersectionObserver' in window) {
    const observer = new IntersectionObserver(entries => {
      if (entries.some(entry => entry.isIntersecting)) { observer.disconnect(); initialize(); initializeWitness(); }
    }, { rootMargin: '700px' });
    observer.observe(figure);
  } else { initialize(); initializeWitness(); }
})();
