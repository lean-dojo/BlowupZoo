/* Progressive enhancement for every generated proof map. No browser graph layout. */
(() => {
  'use strict';
  const M = window.ProofMapModel;
  if (!M) return;
  const instances = new WeakMap(), requests = new Map();
  const fmt = n => Number(n).toLocaleString();
  const el = (tag, cls, text) => {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text !== undefined) e.textContent = text;
    return e;
  };
  const button = (text, label, action) => {
    const b = el('button', '', text); b.type = 'button';
    if (label) b.setAttribute('aria-label', label);
    if (action) b.addEventListener('click', action);
    return b;
  };
  const fetchJSON = path => {
    const url = new URL(path, document.baseURI).href;
    if (!requests.has(url)) requests.set(url, fetch(url, { credentials: 'same-origin', mode: 'same-origin' })
      .then(r => { if (!r.ok) throw new Error('Map request failed'); return r.json(); }));
    return requests.get(url);
  };
  const sourceLink = (url, text) => {
    if (!url) return null;
    const parsed = new URL(url, location.href);
    if (parsed.protocol !== 'https:') return null;
    const a = el('a', '', text); a.href = parsed.href; a.target = '_blank'; a.rel = 'noopener noreferrer'; return a;
  };

  class ProofMap {
    constructor(figure, data) {
      this.figure = figure; this.key = figure.dataset.proofMap; this.model = M.create(data); this.data = data;
      this.viewport = figure.querySelector('.pm-viewport'); this.plane = figure.querySelector('.pm-plane');
      this.svgs = new Map(data.views.map(([v]) => [v, figure.querySelector('svg.pm-view-' + v)]));
      if (!this.viewport || !this.plane || [...this.svgs.values()].some(s => !s)) throw new Error('Map markup missing');
      this.state = { view: 'parts', filters: new Set(this.model.statuses), selected: null, zoom: 1, x: .5, y: .5, progress: 1, speed: 1 };
      this.motion = matchMedia('(prefers-reduced-motion: reduce)');
      this.groups = [...figure.querySelectorAll('svg.pm-svg [data-node]')];
      this.originalTransforms = new Map(this.groups.map(g => [g, g.getAttribute('transform')]));
      this.arrows = [...figure.querySelectorAll('svg.pm-svg [data-from][data-to]')];
      this.shapes = new Map();
      for (const [view, svg] of this.svgs) {
        const vb = svg.viewBox.baseVal;
        this.shapes.set(view, { width: Number(svg.dataset.width) || vb.width, height: Number(svg.dataset.height) || vb.height });
      }
      this.running = false; this.animation = null; this.layoutAnimation = null; this.hovered = null; this.interacted = false;
      for (const name of ['pointerdown', 'keydown', 'input', 'change', 'wheel']) figure.addEventListener(name, () => { this.interacted = true; }, { capture: true, passive: true });
      this.searchHits = null; this.focused = data.nodes[0].id; this.fitted = true;
      this.initControls(); this.initNodes(); this.initNavigation(); this.initDialog();
      figure.classList.add('pm-enhanced');
      this.showView('parts', false); this.fit(false, false);
      const saved = M.decode(location.hash, this.key, this.model);
      if (saved) this.restore(saved);
      else this.refresh();
      window.addEventListener('hashchange', () => this.readHash());
      window.addEventListener('popstate', () => this.readHash());
      this.resize = new ResizeObserver(() => {
        if (this.fitted) this.fit(false, false); else this.drawCamera();
      });
      this.resize.observe(this.viewport);
      document.addEventListener('visibilitychange', () => { if (document.hidden) this.pause(); });
      const motionChanged = () => { this.stopAnimation(); this.pause(); this.finishLayout(); };
      if (this.motion.addEventListener) this.motion.addEventListener('change', motionChanged);
      else this.motion.addListener(motionChanged);
      figure.dataset.pmReady = 'true';
      if (this.key === 'nonuniqueness') document.body.dataset.graphReady = 'true';
    }

    initControls() {
      const f = this.figure, id = 'pm-live-' + this.key;
      for (const input of f.querySelectorAll('input.pm-input')) {
        if (input.type !== 'checkbox' || input.classList.contains('pm-expand')) input.disabled = true;
      }
      this.toolbar = el('div', 'pm-toolbar'); this.toolbar.dataset.pmEnhancement = '';
      this.toolbar.setAttribute('role', 'group'); this.toolbar.setAttribute('aria-label', 'Proof map controls');
      const searchWrap = el('div', 'pm-search');
      const label = el('label', 'sr-only', 'Find a result in this proof map'); label.htmlFor = id + '-search';
      this.search = el('input', 'pm-search-input'); this.search.id = label.htmlFor; this.search.type = 'search';
      this.search.placeholder = 'Find a result…'; this.search.autocomplete = 'off'; this.search.spellcheck = false;
      this.search.setAttribute('role', 'combobox'); this.search.setAttribute('aria-autocomplete', 'list');
      this.search.setAttribute('aria-expanded', 'false'); this.search.setAttribute('aria-controls', id + '-results');
      this.results = el('div', 'pm-search-results'); this.results.id = id + '-results';
      this.results.setAttribute('role', 'listbox'); this.results.setAttribute('aria-label', 'Matching results'); this.results.hidden = true;
      searchWrap.append(label, this.search, this.results); this.toolbar.append(searchWrap);
      this.search.addEventListener('input', () => this.updateSearch());
      this.search.addEventListener('keydown', e => {
        if (e.key === 'Escape' && (this.search.value || !this.results.hidden)) {
          e.preventDefault(); e.stopPropagation(); this.search.value = ''; this.updateSearch();
        }
        if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
          e.preventDefault(); this.searchIndex = M.clamp((this.searchIndex ?? -1) + (e.key === 'ArrowDown' ? 1 : -1), 0, Math.max(0, this.searchResults.length - 1)); this.markSearch();
        }
        if (e.key === 'Enter' && this.searchResults[this.searchIndex >= 0 ? this.searchIndex : 0]) {
          e.preventDefault(); this.chooseSearch(this.searchResults[this.searchIndex >= 0 ? this.searchIndex : 0].id);
        }
      });
      searchWrap.addEventListener('focusout', () => setTimeout(() => {
        if (!searchWrap.contains(document.activeElement)) this.closeSearch();
      }, 0));
      this.search.addEventListener('focus', () => { if (this.search.value.trim()) this.updateSearch(); });
      this.searchResults = [];
      const viewLabel = el('label', 'pm-view-label', 'View');
      this.viewSelect = el('select', 'pm-view-select'); this.viewSelect.setAttribute('aria-label', 'Group the proof map');
      for (const [value, title] of this.data.views) {
        const option = el('option', '', title); option.value = value; this.viewSelect.append(option);
      }
      viewLabel.append(this.viewSelect); this.toolbar.append(viewLabel);
      this.viewSelect.addEventListener('change', () => { this.showView(this.viewSelect.value, true); this.writeHash(); });
      const zoom = el('div', 'pm-zoom'); zoom.setAttribute('role', 'group'); zoom.setAttribute('aria-label', 'Zoom');
      this.zoomOut = button('−', 'Zoom out', () => this.zoomBy(1 / 1.25));
      this.zoomIn = button('+', 'Zoom in', () => this.zoomBy(1.25));
      this.fitButton = button('Fit', 'Fit the whole proof map (0)', () => this.fit(true));
      this.zoomLabel = el('output', 'pm-zoom-value'); this.zoomLabel.setAttribute('aria-label', 'Zoom level');
      zoom.append(this.zoomOut, this.zoomIn, this.fitButton, this.zoomLabel); this.toolbar.append(zoom);
      this.clear = button('Clear', 'Clear the selected result (Escape)', () => this.clearSelection());
      this.expand = button('Expand', 'Expand this proof map');
      this.share = button('Copy link', 'Copy a link to this map view', async () => {
        this.writeHash(false, true);
        try {
          if (!navigator.clipboard?.writeText) throw new Error('Clipboard unavailable');
          await navigator.clipboard.writeText(location.href); this.announce('Map link copied.');
        } catch {
          const input = el('input', 'pm-link-copy'); input.readOnly = true; input.value = location.href;
          input.setAttribute('aria-label', 'Map link to copy'); this.toolbar.append(input); input.select();
          this.announce('Select and copy the map link.'); input.addEventListener('blur', () => input.remove(), { once: true });
        }
      });
      this.toolbar.append(this.clear, this.share, this.expand);
      f.querySelector('.pm-controls').before(this.toolbar);
      this.stage = f.querySelector('.pm-stage'); this.stage.classList.add('pm-live-stage');
      this.panel = el('aside', 'pm-detail'); this.panel.id = id + '-detail'; this.panel.hidden = true;
      this.panel.setAttribute('aria-label', 'Selected proof result'); this.stage.append(this.panel);
      this.tooltip = el('div', 'pm-tooltip'); this.tooltip.id = id + '-tooltip'; this.tooltip.setAttribute('role', 'tooltip'); this.tooltip.hidden = true;
      f.append(this.tooltip);
      this.live = el('p', 'pm-live-status sr-only'); this.live.setAttribute('role', 'status'); this.live.setAttribute('aria-live', 'polite'); f.append(this.live);
      this.selectionCount = el('p', 'pm-selection-count'); this.selectionCount.hidden = true; this.toolbar.after(this.selectionCount);
      this.timeline = el('div', 'pm-timeline'); this.timeline.dataset.pmEnhancement = '';
      this.play = button('Play', 'Play the source-history replay', () => this.running ? this.pause() : this.start());
      this.play.setAttribute('aria-pressed', 'false');
      const timeLabel = el('label', 'sr-only', 'Replay position'); timeLabel.htmlFor = id + '-time';
      this.scrub = el('input', 'pm-scrub'); this.scrub.id = timeLabel.htmlFor;
      this.scrub.type = 'range'; this.scrub.min = '0'; this.scrub.max = '1000'; this.scrub.step = '1'; this.scrub.value = '1000';
      this.scrub.addEventListener('input', () => { this.pause(); this.state.progress = Number(this.scrub.value) / 1000; this.refresh(); this.writeHash(); });
      this.dateLabel = el('output', 'pm-date'); this.dateLabel.htmlFor = this.scrub.id;
      const speedLabel = el('label', 'pm-speed-label', 'Speed');
      this.speedSelect = el('select'); this.speedSelect.setAttribute('aria-label', 'Replay speed');
      for (const speed of [1, 4, 16]) { const o = el('option', '', speed + '×'); o.value = speed; this.speedSelect.append(o); }
      this.speedSelect.addEventListener('change', () => { this.state.speed = Number(this.speedSelect.value); this.lastTick = performance.now(); this.writeHash(); });
      speedLabel.append(this.speedSelect);
      const showAll = button('Show all', 'Show the full timeline', () => { this.pause(); this.state.progress = 1; this.refresh(); this.writeHash(); });
      this.timeline.append(this.play, timeLabel, this.scrub, this.dateLabel, speedLabel, showAll); this.stage.after(this.timeline);
      this.filterInputs = new Map(this.model.statuses.map(status => [status, f.querySelector('#pm-' + this.key + '-f-' + status)]));
      for (const [status, input] of this.filterInputs) if (input) {
        input.setAttribute('aria-label', this.data.statusTitles[status]);
        input.addEventListener('change', () => {
          if (input.checked) this.state.filters.add(status); else this.state.filters.delete(status);
          this.refresh(); this.writeHash();
        });
      }
      this.counts = [...f.querySelectorAll('.pm-counts > div dd')];
      this.initialCounts = this.counts.map(x => x.textContent);
      for (const item of f.querySelectorAll('.pm-counts > div')) item.title = this.data.metricDescription || '';
      this.empty = el('div', 'pm-empty', 'No results at this position with these filters.'); this.empty.hidden = true; this.viewport.append(this.empty);
      this.help = el('details', 'pm-navigation-help');
      this.help.append(el('summary', '', 'Map controls'));
      this.help.append(el('p', '', 'Drag the background to pan. Pinch, or hold Ctrl while scrolling, to zoom. Use arrow keys on the map to pan, or on a result to follow the arrows. Enter selects, + and − zoom, 0 fits the map, and Escape clears the selection.'));
      this.timeline.after(this.help);
    }

    updateSearch() {
      this.searchResults = M.search(this.model, this.search.value);
      this.searchHits = this.search.value.trim() ? new Set(this.searchResults.map(n => n.id)) : null;
      this.results.replaceChildren(); this.searchIndex = -1;
      const shown = this.searchResults.slice(0, 12); this.searchResults = shown;
      for (const [i, node] of shown.entries()) {
        const option = el('div', 'pm-search-option'); option.id = 'pm-live-' + this.key + '-result-' + i;
        option.setAttribute('role', 'option'); option.setAttribute('aria-selected', 'false');
        option.append(el('strong', '', node.title), el('span', 'pm-result-status', this.data.statusTitles[node.status]));
        const statement = M.statements(node)[0]?.statement;
        if (statement) option.append(el('span', 'pm-result-statement', statement.split('\n')[0]));
        option.addEventListener('pointerdown', e => e.preventDefault());
        option.addEventListener('click', () => this.chooseSearch(node.id)); this.results.append(option);
      }
      if (!shown.length && this.search.value.trim()) this.results.append(el('div', 'pm-no-results', 'No matching result.'));
      const open = Boolean(this.search.value.trim()); this.results.hidden = !open; this.search.setAttribute('aria-expanded', String(open));
      this.search.removeAttribute('aria-activedescendant'); this.paint();
    }

    markSearch() {
      [...this.results.querySelectorAll('[role=option]')].forEach((o, i) => {
        o.setAttribute('aria-selected', String(i === this.searchIndex));
        if (i === this.searchIndex) { this.search.setAttribute('aria-activedescendant', o.id); o.scrollIntoView({ block: 'nearest' }); }
      });
    }
    closeSearch() { this.results.hidden = true; this.search.setAttribute('aria-expanded', 'false'); this.search.removeAttribute('aria-activedescendant'); }
    chooseSearch(id) { this.closeSearch(); this.selectNode(id, true, true); }
    announce(text) { this.live.textContent = text; }

    initNodes() {
      for (const group of this.groups) {
        const id = group.dataset.node, node = this.model.nodes.get(id); if (!node) continue;
        group.setAttribute('role', 'button'); group.setAttribute('tabindex', '-1'); group.setAttribute('aria-pressed', 'false');
        group.setAttribute('aria-label', node.title + '. ' + this.data.statusTitles[node.status]);
        for (const a of group.querySelectorAll('a')) a.setAttribute('tabindex', '-1');
        group.addEventListener('click', e => {
          if (e.ctrlKey || e.metaKey || e.shiftKey || e.altKey) return;
          e.preventDefault(); e.stopPropagation(); if (!this.suppressClick) this.selectNode(id, false, true);
        });
        group.addEventListener('mouseenter', () => this.hover(id, group));
        group.addEventListener('mouseleave', () => this.unhover());
        group.addEventListener('focus', () => this.hover(id, group));
        group.addEventListener('blur', () => this.unhover());
        group.addEventListener('keydown', e => {
          if (['Enter', ' '].includes(e.key)) { e.preventDefault(); e.stopPropagation(); this.selectNode(id, true, true); }
          else if (['ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight'].includes(e.key)) {
            e.preventDefault(); e.stopPropagation(); this.moveNodeFocus(id, e.key);
          }
        });
      }
    }

    moveNodeFocus(id, direction) {
      const visible = M.visible(this.model, this.state.filters, this.state.progress), boxes = this.data.layout[this.state.view];
      const center = key => [(boxes[key][0] + boxes[key][2]) / 2, (boxes[key][1] + boxes[key][3]) / 2];
      const [x, y] = center(id);
      let pool = [...(direction === 'ArrowUp' ? this.model.up.get(id) : direction === 'ArrowDown' ? this.model.down.get(id) : visible)].filter(k => k !== id && visible.has(k));
      if (direction === 'ArrowLeft' || direction === 'ArrowRight') {
        pool = pool.filter(k => direction === 'ArrowLeft' ? center(k)[0] < x - .001 : center(k)[0] > x + .001);
        const rank = pool.filter(k => Math.abs(center(k)[1] - y) <= Math.max(.025, boxes[id][3] - boxes[id][1]));
        if (rank.length) pool = rank;
      }
      pool.sort((a, b) => {
        const distance = k => Math.abs(center(k)[0] - x) + 4 * Math.abs(center(k)[1] - y);
        return distance(a) - distance(b);
      });
      if (pool.length) {
        this.focused = pool[0]; this.paint();
        const box = boxes[pool[0]];
        this.camera(this.state.zoom, (box[0] + box[2]) / 2, (box[1] + box[3]) / 2);
        this.svgs.get(this.state.view).querySelector('[data-node="' + CSS.escape(pool[0]) + '"]').focus({ preventScroll: true });
      }
    }

    hover(id, group) {
      this.hovered = id; this.hoverGroup = group; this.paint(); const node = this.model.nodes.get(id);
      this.tooltip.replaceChildren(el('strong', '', node.title), el('span', '', this.data.statusTitles[node.status]), el('span', '', node.description));
      const statement = M.statements(node)[0]?.statement;
      if (statement) this.tooltip.append(el('code', '', statement.length > 220 ? statement.slice(0, 219) + '…' : statement));
      this.tooltip.hidden = false;
      // Some SVG engines include text-origin bounds in a group's rectangle.
      const r = (group.querySelector('path,polygon,ellipse') || group).getBoundingClientRect(), tip = this.tooltip.getBoundingClientRect();
      this.tooltip.style.left = M.clamp(r.left + r.width / 2 - tip.width / 2, 8, innerWidth - tip.width - 8) + 'px';
      this.tooltip.style.top = M.clamp(r.bottom + 8, 8, innerHeight - tip.height - 8) + 'px';
      group.setAttribute('aria-describedby', this.tooltip.id);
    }
    unhover() { if (this.hoverGroup) this.hoverGroup.removeAttribute('aria-describedby'); this.hovered = null; this.hoverGroup = null; this.tooltip.hidden = true; this.paint(); }

    selectNode(id, focusPanel = false, center = false) {
      const node = this.model.nodes.get(id); if (!node) return;
      this.pause(); this.state.selected = id; this.focused = id;
      this.state.filters.add(node.status);
      this.state.progress = Math.max(this.state.progress, this.data.growth[id] || 0);
      this.showDetail(node); this.refresh();
      this.focusNode(id, center || focusPanel);
      this.writeHash(true);
      if (focusPanel) this.panel.querySelector('h4').focus({ preventScroll: innerWidth > 800 });
      this.announce(node.title + ' selected.');
    }

    showDetail(node) {
      this.panel.replaceChildren(); this.panel.hidden = false; this.stage.classList.add('pm-has-selection');
      const head = el('div', 'pm-detail-heading'), title = el('h4', '', node.title); title.tabIndex = -1;
      head.append(title, button('×', 'Close selected result', () => this.clearSelection(true))); this.panel.append(head);
      const tag = el('span', 'pm-detail-status pm-c-' + node.status, this.data.statusTitles[node.status]); this.panel.append(tag);
      this.panel.append(el('p', 'pm-detail-description', node.description));
      const sourceBlock = this.figure.querySelector('#pm-' + this.key + '-s-' + CSS.escape(node.id));
      const code = sourceBlock ? [...sourceBlock.querySelectorAll('.pm-code')] : [];
      if (code.length) for (const statement of code) this.panel.append(statement.cloneNode(true));
      else for (const statement of M.statements(node)) {
        const p = el('pre', 'pm-code'); p.append(el('code', '', statement.statement)); this.panel.append(p);
      }
      if (!M.statements(node).length) this.panel.append(el('p', 'pm-detail-note', this.data.statusTitles[node.status]));
      const size = el('dl', 'pm-detail-size');
      for (const [label, k] of [['Declarations reached before another box', 'declarations'], ['Lines in those declarations', 'lines'], ['Certified computations reached', 'certificates']]) {
        size.append(el('dt', '', label), el('dd', '', fmt(node.supply[k])));
      }
      this.panel.append(size);
      const links = el('div', 'pm-detail-links');
      if (node.section) {
        const a = el('a', '', 'Read the explanation'); a.href = node.section;
        a.addEventListener('click', () => { this.interacted = false; clearTimeout(this.hashTimer); if (this.dialog.open) this.dialog.close(); }); links.append(a);
      }
      const seen = new Set();
      for (const statement of M.statements(node)) if (statement.url && !seen.has(statement.url)) {
        const a = sourceLink(statement.url, 'Lean source ↗');
        if (a) { a.title = statement.declaration; links.append(a); seen.add(statement.url); }
      }
      this.panel.append(links);
      for (const [heading, ids] of [['Uses', this.model.up.get(node.id)], ['Used by', this.model.down.get(node.id)]]) {
        this.panel.append(el('h5', '', heading));
        if (!ids.size) { this.panel.append(el('p', 'pm-related-empty', 'None drawn.')); continue; }
        const list = el('ul', 'pm-related');
        for (const id of ids) { const li = el('li'); li.append(button(this.model.nodes.get(id).title, null, () => this.selectNode(id, true, true))); list.append(li); }
        this.panel.append(list);
      }
    }

    clearSelection(focusMap = false) {
      this.state.selected = null; this.panel.hidden = true; this.panel.replaceChildren(); this.stage.classList.remove('pm-has-selection');
      this.refresh(); this.writeHash(); this.announce('Selection cleared.');
      if (focusMap) this.viewport.focus({ preventScroll: innerWidth > 800 });
    }

    refresh() {
      const ids = M.visible(this.model, this.state.filters, this.state.progress), count = M.counts(this.model, ids, this.state.progress);
      this.counts[0].textContent = fmt(count.results); this.counts[1].textContent = fmt(count.uses);
      if (count.source) for (const [i, key] of [[2, 'declarations'], [3, 'lines'], [4, 'modules'], [5, 'certificates']]) this.counts[i].textContent = fmt(count.source[key]);
      this.counts[6].textContent = fmt(count.parts);
      this.figure.dataset.pmVisible = String(ids.size);
      this.figure.dataset.pmProgress = this.state.progress.toFixed(5);
      this.clear.disabled = !this.state.selected;
      this.panel.toggleAttribute('data-result-hidden', Boolean(this.state.selected && !ids.has(this.state.selected)));
      for (const [status, input] of this.filterInputs) if (input) input.checked = this.state.filters.has(status);
      this.scrub.value = Math.round(this.state.progress * 1000); this.speedSelect.value = this.state.speed;
      const stamp = M.date(this.model, this.state.progress);
      const date = stamp === null ? 'Date unavailable' : new Intl.DateTimeFormat(undefined, { month: 'long', year: 'numeric', timeZone: 'UTC' }).format(stamp * 1000);
      this.dateLabel.textContent = date; this.scrub.setAttribute('aria-valuetext', Math.round(this.state.progress * 100) + '%; ' + date);
      this.empty.hidden = ids.size > 0;
      if (this.state.selected) {
        const before = M.closure(this.state.selected, this.model.up), after = M.closure(this.state.selected, this.model.down);
        this.selectionCount.hidden = false; this.selectionCount.textContent = before.size + ' prerequisites · ' + after.size + ' dependent results';
      } else this.selectionCount.hidden = true;
      this.paint();
    }

    paint() {
      const ids = M.visible(this.model, this.state.filters, this.state.progress);
      const active = this.state.selected || this.hovered;
      const before = active ? M.closure(active, this.model.up) : new Set(), after = active ? M.closure(active, this.model.down) : new Set();
      if (!ids.has(this.focused)) this.focused = [...ids][0] || this.focused;
      for (const group of this.groups) {
        const id = group.dataset.node, shown = ids.has(id), selected = id === this.state.selected;
        group.classList.toggle('pm-excluded', !shown); group.setAttribute('aria-hidden', String(!shown));
        group.classList.toggle('is-selected', selected); group.classList.toggle('is-upstream', before.has(id)); group.classList.toggle('is-downstream', after.has(id));
        group.classList.toggle('pm-search-hit', Boolean(this.searchHits?.has(id)));
        group.setAttribute('aria-pressed', String(selected));
        const svg = this.svgs.get(this.state.view);
        group.tabIndex = shown && id === this.focused && svg.contains(group) ? 0 : -1;
        const muted = active ? id !== active && !before.has(id) && !after.has(id) : this.searchHits && !this.searchHits.has(id);
        group.classList.toggle('is-muted', Boolean(muted)); group.style.opacity = muted ? '.18' : '1';
        const hl = selected ? 'var(--green)' : before.has(id) ? 'var(--pm-up)' : after.has(id) ? 'var(--pm-down)' : this.searchHits?.has(id) ? 'var(--green)' : '';
        group.style.setProperty('--hl', hl); group.style.setProperty('--hlw', hl ? '2.2px' : '1.15px');
      }
      for (const group of this.arrows) {
        const { from, to } = group.dataset, shown = ids.has(from) && ids.has(to);
        group.classList.toggle('pm-excluded', !shown); group.setAttribute('aria-hidden', 'true');
        const up = active && (from === active || before.has(from)) && (to === active || before.has(to));
        const down = active && (from === active || after.has(from)) && (to === active || after.has(to));
        group.style.opacity = active && !up && !down ? '.12' : '1';
        group.style.setProperty('--hl', up ? 'var(--pm-up)' : down ? 'var(--pm-down)' : '');
      }
    }

    dimensions() { return this.shapes.get(this.state.view); }
    fitZoom() {
      const { width, height } = this.dimensions();
      return M.clamp(Math.min((this.viewport.clientWidth - 32) / width, (this.viewport.clientHeight - 32) / height, 1), .01, 1);
    }
    minimumZoom() { return Math.min(.25, this.fitZoom()); }
    drawCamera() {
      const { width, height } = this.dimensions(), z = this.state.zoom;
      const w = this.viewport.clientWidth, h = this.viewport.clientHeight;
      this.plane.style.width = (width * z + w) + 'px'; this.plane.style.height = (height * z + h) + 'px';
      for (const [view, svg] of this.svgs) {
        const size = this.shapes.get(view);
        svg.style.width = size.width + 'px'; svg.style.height = size.height + 'px'; svg.style.maxWidth = 'none';
        svg.style.left = (w / 2) + 'px'; svg.style.top = (h / 2) + 'px'; svg.style.transform = 'scale(' + z + ')';
      }
      this.viewport.scrollLeft = width * z * this.state.x; this.viewport.scrollTop = height * z * this.state.y;
      this.zoomLabel.textContent = Math.round(z * 100) + '%'; this.zoomOut.disabled = z <= this.minimumZoom() + .00001; this.zoomIn.disabled = z >= 3.9999;
      this.figure.dataset.pmZoom = z.toFixed(4);
    }

    stopAnimation() { if (this.animation) cancelAnimationFrame(this.animation); this.animation = null; }
    camera(zoom, x, y, animate = false) {
      this.stopAnimation();
      const from = { zoom: this.state.zoom, x: this.state.x, y: this.state.y };
      const to = { zoom: M.clamp(zoom, this.minimumZoom(), 4), x: M.clamp(x, 0, 1), y: M.clamp(y, 0, 1) };
      if (!animate || this.motion.matches) { Object.assign(this.state, to); this.drawCamera(); return; }
      const start = performance.now();
      const tick = now => {
        const p = M.clamp((now - start) / 300, 0, 1), ease = 1 - (1 - p) ** 3;
        for (const k of ['zoom', 'x', 'y']) this.state[k] = from[k] + (to[k] - from[k]) * ease;
        this.drawCamera();
        if (p < 1) this.animation = requestAnimationFrame(tick);
        else { this.animation = null; this.writeHash(); }
      };
      this.animation = requestAnimationFrame(tick);
    }
    zoomBy(factor, pointer) {
      this.fitted = false; const rect = this.viewport.getBoundingClientRect();
      const px = pointer ? pointer.x - rect.left - this.viewport.clientLeft : this.viewport.clientWidth / 2;
      const py = pointer ? pointer.y - rect.top - this.viewport.clientTop : this.viewport.clientHeight / 2;
      const { width, height } = this.dimensions(), z = this.state.zoom, next = M.clamp(z * factor, this.minimumZoom(), 4);
      const wx = (this.viewport.scrollLeft + px - this.viewport.clientWidth / 2) / z;
      const wy = (this.viewport.scrollTop + py - this.viewport.clientHeight / 2) / z;
      this.camera(next, (wx * next - px + this.viewport.clientWidth / 2) / (width * next), (wy * next - py + this.viewport.clientHeight / 2) / (height * next));
      for (const input of this.figure.querySelectorAll('input[name="pm-' + this.key + '-zoom"]')) input.checked = false;
      this.writeHash();
    }
    fit(animate = false, save = true) {
      this.fitted = true;
      this.camera(this.fitZoom(), .5, .5, animate);
      if (save) this.writeHash();
    }
    focusNode(id, animate = true) {
      const box = this.data.layout[this.state.view][id], { width } = this.dimensions();
      const zoom = M.clamp(220 / ((box[2] - box[0]) * width), .5, 2);
      this.fitted = false; this.camera(zoom, (box[0] + box[2]) / 2, (box[1] + box[3]) / 2, animate);
    }

    finishLayout() {
      if (this.layoutAnimation) cancelAnimationFrame(this.layoutAnimation);
      this.layoutAnimation = null;
      for (const group of this.groups) {
        group.style.transform = '';
        const original = this.originalTransforms.get(group);
        if (original === null) group.removeAttribute('transform'); else group.setAttribute('transform', original);
      }
      for (const svg of this.svgs.values()) for (const e of svg.querySelectorAll('.pm-edge,.pm-compare,.pm-supply')) e.style.removeProperty('visibility');
    }
    showView(view, animate = false) {
      if (!this.svgs.has(view)) return;
      this.finishLayout(); this.stopAnimation();
      const old = this.state.view, oldSize = this.shapes.get(old), newSize = this.shapes.get(view);
      this.state.view = view; this.viewSelect.value = view;
      for (const [v, svg] of this.svgs) { svg.classList.toggle('pm-active-view', v === view); svg.setAttribute('aria-hidden', String(v !== view)); }
      const input = this.figure.querySelector('#pm-' + this.key + '-v-' + view); if (input) input.checked = true;
      this.drawCamera(); this.paint();
      if (animate && !this.motion.matches && old !== view) {
        const svg = this.svgs.get(view), deltas = [];
        const unitX = svg.viewBox.baseVal.width / newSize.width, unitY = svg.viewBox.baseVal.height / newSize.height;
        for (const group of svg.querySelectorAll('[data-node]')) {
          const a = this.data.layout[old][group.dataset.node], b = this.data.layout[view][group.dataset.node];
          deltas.push([group, (((a[0] + a[2]) * oldSize.width - (b[0] + b[2]) * newSize.width) / 2 + this.state.x * (newSize.width - oldSize.width)) * unitX,
            (((a[1] + a[3]) * oldSize.height - (b[1] + b[3]) * newSize.height) / 2 + this.state.y * (newSize.height - oldSize.height)) * unitY]);
        }
        const edges = [...svg.querySelectorAll('.pm-edge,.pm-compare,.pm-supply')]; edges.forEach(e => { e.style.visibility = 'hidden'; });
        const start = performance.now();
        const tick = now => {
          const p = M.clamp((now - start) / 300, 0, 1), remain = (1 - p) ** 3;
          for (const [g, x, y] of deltas) g.setAttribute('transform', 'translate(' + x * remain + ' ' + y * remain + ')');
          if (p < 1) this.layoutAnimation = requestAnimationFrame(tick); else this.finishLayout();
        };
        tick(start);
      }
    }

    initNavigation() {
      this.figure.addEventListener('keydown', e => {
        if (e.key === 'Escape' && this.state.selected && !e.defaultPrevented) {
          e.preventDefault(); e.stopPropagation(); this.clearSelection(true);
        }
      });
      this.viewport.addEventListener('wheel', e => {
        if (!e.ctrlKey) return;
        e.preventDefault(); this.unhover();
        const unit = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? this.viewport.clientHeight : 1;
        this.zoomBy(Math.exp(-e.deltaY * unit / 300), { x: e.clientX, y: e.clientY });
      }, { passive: false });
      this.viewport.addEventListener('scroll', () => {
        const { width, height } = this.dimensions(), z = this.state.zoom;
        this.state.x = M.clamp(this.viewport.scrollLeft / (width * z), 0, 1);
        this.state.y = M.clamp(this.viewport.scrollTop / (height * z), 0, 1);
        this.tooltip.hidden = true; if (!this.animation) this.writeHash();
      }, { passive: true });
      this.viewport.addEventListener('pointerdown', e => {
        if (e.pointerType === 'touch' || e.button !== 0 || e.target.closest('[data-node],a,button,input,select')) return;
        this.stopAnimation(); this.drag = { x: e.clientX, y: e.clientY, left: this.viewport.scrollLeft, top: this.viewport.scrollTop, id: e.pointerId, moved: false };
        this.viewport.setPointerCapture(e.pointerId);
      });
      this.viewport.addEventListener('pointermove', e => {
        const d = this.drag; if (!d) return;
        if (Math.hypot(e.clientX - d.x, e.clientY - d.y) < 4 && !d.moved) return;
        d.moved = true; this.viewport.classList.add('pm-dragging'); this.unhover();
        this.viewport.scrollLeft = d.left - (e.clientX - d.x); this.viewport.scrollTop = d.top - (e.clientY - d.y);
      });
      const endDrag = () => {
        if (!this.drag) return; this.suppressClick = this.drag.moved;
        this.drag = null; this.viewport.classList.remove('pm-dragging');
        setTimeout(() => { this.suppressClick = false; }, 0); this.writeHash();
      };
      this.viewport.addEventListener('pointerup', endDrag); this.viewport.addEventListener('pointercancel', endDrag);
      this.viewport.addEventListener('keydown', e => {
        if (e.target.closest('input,select,textarea,button') || e.altKey || e.metaKey || e.ctrlKey) return;
        if (e.key === '+' || e.key === '=') { e.preventDefault(); this.zoomBy(1.25); }
        else if (e.key === '-' || e.key === '−') { e.preventDefault(); this.zoomBy(1 / 1.25); }
        else if (e.key === '0') { e.preventDefault(); this.fit(true); }
        else if (e.key === 'Escape' && this.state.selected) { e.preventDefault(); this.clearSelection(); }
        else if (['ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown'].includes(e.key)) {
          e.preventDefault(); const step = e.shiftKey ? 160 : 50;
          this.viewport.scrollBy({ left: e.key === 'ArrowLeft' ? -step : e.key === 'ArrowRight' ? step : 0,
            top: e.key === 'ArrowUp' ? -step : e.key === 'ArrowDown' ? step : 0 });
        }
      });
      const pinch = touches => {
        const a = touches[0], b = touches[1];
        return { distance: Math.hypot(a.clientX - b.clientX, a.clientY - b.clientY), x: (a.clientX + b.clientX) / 2, y: (a.clientY + b.clientY) / 2 };
      };
      this.viewport.addEventListener('touchstart', e => { if (e.touches.length === 2) { this.pinch = pinch(e.touches); e.preventDefault(); this.stopAnimation(); } }, { passive: false });
      this.viewport.addEventListener('touchmove', e => {
        if (e.touches.length !== 2 || !this.pinch) return;
        e.preventDefault(); const next = pinch(e.touches), old = this.pinch;
        this.zoomBy(next.distance / old.distance, next);
        this.viewport.scrollLeft -= next.x - old.x; this.viewport.scrollTop -= next.y - old.y; this.pinch = next;
      }, { passive: false });
      this.viewport.addEventListener('touchend', e => { if (e.touches.length < 2) this.pinch = null; });
      let gestureScale = 1;
      this.viewport.addEventListener('gesturestart', e => { e.preventDefault(); gestureScale = 1; }, { passive: false });
      this.viewport.addEventListener('gesturechange', e => { e.preventDefault(); if (!this.pinch) this.zoomBy(e.scale / gestureScale, { x: e.clientX, y: e.clientY }); gestureScale = e.scale; }, { passive: false });
    }

    start() {
      if (this.state.progress >= 1) this.state.progress = 0;
      this.running = true; this.play.textContent = 'Pause'; this.play.setAttribute('aria-pressed', 'true');
      this.lastTick = performance.now();
      const tick = now => {
        if (!this.running) return;
        this.state.progress = Math.min(1, this.state.progress + (now - this.lastTick) / 24000 * this.state.speed); this.lastTick = now;
        this.refresh();
        if (this.state.progress < 1) this.replayFrame = requestAnimationFrame(tick);
        else this.pause();
      };
      this.replayFrame = requestAnimationFrame(tick); this.announce('Replay playing.');
    }
    pause() {
      const wasRunning = this.running;
      if (this.replayFrame) cancelAnimationFrame(this.replayFrame);
      this.replayFrame = null; this.running = false; this.play.textContent = 'Play'; this.play.setAttribute('aria-pressed', 'false');
      if (wasRunning) this.writeHash();
    }

    initDialog() {
      const placeholder = el('span', 'pm-home'); this.figure.before(placeholder); this.home = placeholder;
      this.dialog = el('dialog', 'pm-dialog'); this.dialog.id = 'pm-live-' + this.key + '-dialog';
      const title = el('h2', 'sr-only', 'Expanded proof map'); title.id = this.dialog.id + '-title'; this.dialog.append(title);
      this.dialog.setAttribute('aria-labelledby', title.id); document.body.append(this.dialog);
      this.expand.setAttribute('aria-haspopup', 'dialog'); this.expand.setAttribute('aria-controls', this.dialog.id); this.expand.setAttribute('aria-expanded', 'false');
      this.expand.addEventListener('click', () => {
        if (this.dialog.open) this.dialog.close();
        else if (this.dialog.showModal) { this.dialog.append(this.figure); this.dialog.showModal(); this.expand.textContent = 'Close'; this.expand.setAttribute('aria-expanded', 'true'); this.fit(false); this.search.focus(); }
      });
      this.dialog.addEventListener('cancel', e => {
        if (this.state.selected) { e.preventDefault(); this.clearSelection(); }
      });
      this.dialog.addEventListener('keydown', e => {
        if (e.key !== 'Escape' || e.defaultPrevented) return;
        e.preventDefault();
        if (this.state.selected) this.clearSelection(true); else this.dialog.close();
      });
      this.dialog.addEventListener('close', () => {
        this.home.after(this.figure); this.expand.textContent = 'Expand'; this.expand.setAttribute('aria-expanded', 'false'); this.drawCamera(); this.expand.focus({ preventScroll: true });
      });
      window.addEventListener('beforeprint', () => { if (this.dialog.open) { this.dialog.close(); this.home.after(this.figure); } this.pause(); });
    }

    writeHash(push = false, immediate = false) {
      if (this.restoring || !this.interacted) return;
      clearTimeout(this.hashTimer);
      const write = () => {
        const hash = M.encode(this.key, this.state);
        if (location.hash !== hash) history[push ? 'pushState' : 'replaceState'](null, '', hash);
      };
      if (push || immediate) write(); else this.hashTimer = setTimeout(write, 160);
    }
    readHash() { clearTimeout(this.hashTimer); this.interacted = false; const saved = M.decode(location.hash, this.key, this.model); if (saved) this.restore(saved); }
    restore(saved) {
      this.restoring = true; this.pause(); this.stopAnimation(); Object.assign(this.state, saved); this.fitted = false;
      if (saved.selected) this.focused = saved.selected;
      this.showView(saved.view, false);
      if (saved.selected) this.showDetail(this.model.nodes.get(saved.selected));
      else { this.panel.hidden = true; this.stage.classList.remove('pm-has-selection'); }
      this.refresh(); this.drawCamera(); this.restoring = false;
      if (location.hash.startsWith('#pm=')) this.viewport.scrollIntoView({ block: 'center', behavior: 'instant' });
    }
  }

  async function initialize(figure) {
    if (instances.has(figure)) return instances.get(figure);
    const promise = (async () => {
      try {
        const data = await fetchJSON(figure.dataset.graph || 'assets/proof-maps/' + figure.dataset.proofMap + '.json');
        if (figure.dataset.counts) {
          const inventory = await fetchJSON(figure.dataset.counts), m = inventory.modules;
          if (!m || data.metricTotals?.modules !== m.total + m.general ||
              data.metricTotals?.lines !== m.totalLines + m.generalLines ||
              data.metricTotals?.certificates !== m.certificates) throw new Error('Source inventory mismatch');
        }
        return new ProofMap(figure, data);
      } catch (error) {
        console.warn('Proof map enhancement unavailable:', error);
        const status = el('p', 'pm-load-error', 'The interactive map could not load. The static controls and statements remain available.');
        status.setAttribute('role', 'status'); figure.append(status); return null;
      }
    })();
    instances.set(figure, promise); return promise;
  }
  function initializeAll(root = document) { return Promise.all([...root.querySelectorAll('figure[data-proof-map]')].map(initialize)); }
  window.ProofMaps = { initialize, initializeAll };
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', () => initializeAll(), { once: true });
  else initializeAll();
})();
