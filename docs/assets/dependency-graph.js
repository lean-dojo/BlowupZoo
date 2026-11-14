(() => {
  'use strict';

  function element(tag, className, text) {
    const node = document.createElement(tag);
    if (className) node.className = className;
    if (text !== undefined) node.textContent = text;
    return node;
  }

  async function loadJSON(path) {
    const response = await fetch(path, { credentials: 'same-origin', mode: 'same-origin' });
    if (!response.ok) throw new Error('Archive request failed');
    return response.json();
  }

  async function initialize() {
    const section = document.getElementById('proof-dependency-graph');
    // Generated proof maps use the per-figure viewer. Keep this adapter for older figures.
    if (section && section.hasAttribute('data-proof-map')) return;
    if (!section || section.dataset.dependencyInitialized) return;
    section.dataset.dependencyInitialized = 'true';
    const find = id => document.getElementById(id);
    const viewport = find('dependency-viewport');
    const svg = find('dependency-svg');
    const select = find('dependency-select');
    const clear = find('dependency-clear');
    const zoomIn = find('dependency-zoom-in');
    const zoomOut = find('dependency-zoom-out');
    const fit = find('dependency-fit');
    const expand = find('dependency-expand');
    const workspace = find('dependency-workspace');
    const home = find('dependency-home');
    const detail = find('dependency-detail');
    const status = find('dependency-status');
    const required = [viewport, svg, select, clear, zoomIn, zoomOut, fit, expand,
      workspace, home, detail, status];
    if (required.some(node => !node)) {
      if (status) {
        status.classList.remove('sr-only');
        status.textContent = 'The interactive dependency graph could not be initialized.';
      }
      return;
    }

    status.setAttribute('role', 'status');
    let sourceWarning = '';
    function announce(message, error = false) {
      status.textContent = message + sourceWarning;
      status.classList.toggle('sr-only', !error && !sourceWarning);
      status.classList.toggle('dependency-error', error || Boolean(sourceWarning));
    }

    let baseWidth = Math.max(viewport.clientWidth, 850);
    let zoom = 1;
    let fitted = false;
    function applyZoom() {
      zoom = Math.min(2.5, Math.max(0.4, zoom));
      svg.style.width = `${Math.round(baseWidth * zoom)}px`;
      svg.style.height = 'auto';
      svg.style.maxWidth = 'none';
      zoomOut.disabled = zoom <= 0.4;
      zoomIn.disabled = zoom >= 2.5;
    }
    function fitGraph() {
      baseWidth = Math.max(viewport.clientWidth, 850);
      zoom = Math.max(viewport.clientWidth, 700) / baseWidth;
      fitted = true;
      applyZoom();
    }
    zoomIn.addEventListener('click', () => {
      fitted = false;
      zoom *= 1.25;
      applyZoom();
    });
    zoomOut.addEventListener('click', () => {
      fitted = false;
      zoom /= 1.25;
      applyZoom();
    });
    fit.addEventListener('click', fitGraph);
    window.addEventListener('resize', () => {
      if (fitted) fitGraph();
    }, { passive: true });
    applyZoom();

    const dialog = element('dialog', 'dependency-dialog');
    dialog.id = 'dependency-dialog';
    dialog.setAttribute('aria-labelledby', 'dependency-dialog-title');
    const dialogHeader = element('div', 'dependency-dialog-header');
    const dialogTitle = element('h2', '', 'Proof dependencies');
    dialogTitle.id = 'dependency-dialog-title';
    const close = element('button', 'dependency-dialog-close', 'Close expanded graph');
    close.type = 'button';
    close.setAttribute('aria-label', 'Close expanded dependency graph');
    dialogHeader.append(dialogTitle, close);
    dialog.append(dialogHeader);
    document.body.append(dialog);
    let returnFocus = true;
    function restoreWorkspace() {
      home.append(workspace);
      expand.setAttribute('aria-expanded', 'false');
      if (fitted) fitGraph();
      if (returnFocus) expand.focus({ preventScroll: true });
      returnFocus = true;
    }
    dialog.addEventListener('close', restoreWorkspace);
    close.addEventListener('click', () => dialog.close());
    expand.setAttribute('aria-haspopup', 'dialog');
    expand.setAttribute('aria-controls', dialog.id);
    expand.setAttribute('aria-expanded', 'false');
    expand.addEventListener('click', () => {
      if (dialog.open) return;
      if (typeof dialog.showModal !== 'function') {
        announce('Expanded view is unavailable in this browser. Use the zoom controls instead.', true);
        return;
      }
      dialog.append(workspace);
      dialog.showModal();
      expand.setAttribute('aria-expanded', 'true');
      fitGraph();
      close.focus();
    });
    window.addEventListener('beforeprint', () => {
      if (dialog.open) {
        returnFocus = false;
        dialog.close();
        // Restore synchronously so printing does not depend on the queued close event.
        home.append(workspace);
        expand.setAttribute('aria-expanded', 'false');
      }
    });

    select.disabled = clear.disabled = true;
    announce('Loading proof dependencies…');
    const [graphResult, sourcesResult] = await Promise.allSettled([
      loadJSON('assets/proof-dependencies.json'), loadJSON('assets/sources.json')
    ]);
    if (graphResult.status !== 'fulfilled') {
      announce('Proof dependency details could not be loaded. The static diagram remains available; reload the page to try again.', true);
      return;
    }
    const graph = graphResult.value;
    if (!graph || !Array.isArray(graph.nodes) || !Array.isArray(graph.edges) ||
        !graph.nodes.length || graph.nodes.some(node => !node || typeof node.id !== 'string' ||
          !node.id || typeof node.title !== 'string' || typeof node.description !== 'string' ||
          typeof node.section !== 'string' || !Array.isArray(node.sources))) {
      announce('The dependency data could not be read. The static diagram remains available.', true);
      return;
    }
    const nodes = new Map(graph.nodes.map(node => [node.id, node]));
    if (nodes.size !== graph.nodes.length || graph.edges.some(edge =>
      !Array.isArray(edge) || edge.length !== 2 || !nodes.has(edge[0]) || !nodes.has(edge[1]))) {
      announce('The dependency data contains invalid links. The static diagram remains available.', true);
      return;
    }
    const sourceArchiveValid = sourcesResult.status === 'fulfilled' && sourcesResult.value &&
      typeof sourcesResult.value === 'object' && !Array.isArray(sourcesResult.value);
    const sources = sourceArchiveValid ? sourcesResult.value : {};
    if (!sourceArchiveValid) {
      sourceWarning = ' Lean source references could not be loaded.';
    }
    const upstream = new Map(graph.nodes.map(node => [node.id, new Set()]));
    const downstream = new Map(graph.nodes.map(node => [node.id, new Set()]));
    graph.edges.forEach(([from, to]) => {
      upstream.get(to).add(from);
      downstream.get(from).add(to);
    });
    const nodeGroups = Array.from(svg.querySelectorAll('[data-node]'));
    const edgeGroups = Array.from(svg.querySelectorAll('[data-from][data-to]'));
    const highlightClasses = ['is-selected', 'is-upstream', 'is-downstream', 'is-muted'];

    function transitive(start, adjacency) {
      const seen = new Set([start]);
      const pending = [start];
      while (pending.length) {
        const current = pending.pop();
        adjacency.get(current).forEach(id => {
          if (!seen.has(id)) {
            seen.add(id);
            pending.push(id);
          }
        });
      }
      seen.delete(start);
      return seen;
    }

    function clearHighlight() {
      nodeGroups.concat(edgeGroups).forEach(group => group.classList.remove(...highlightClasses));
      nodeGroups.forEach(group => group.setAttribute('aria-pressed', 'false'));
    }

    function resetDetail() {
      detail.replaceChildren();
      detail.hidden = true;
    }

    function relatedResults(title, ids) {
      if (!ids.size) return;
      const group = element('div', 'dependency-related');
      group.append(element('h5', '', title));
      const list = element('ul', 'dependency-related-list');
      graph.nodes.filter(node => ids.has(node.id)).forEach(node => {
        const item = element('li');
        const button = element('button', 'dependency-related-button', node.title);
        button.type = 'button';
        button.addEventListener('click', () => selectNode(node.id, true, true));
        item.append(button);
        list.append(item);
      });
      group.append(list);
      detail.append(group);
    }

    function showDetail(node) {
      detail.replaceChildren();
      detail.hidden = false;
      detail.append(element('h4', 'dependency-detail-title', node.title));
      detail.append(element('p', 'dependency-description', node.description));
      const proof = element('a', 'dependency-proof-link', 'Read the proof');
      proof.href = `#${node.section.replace(/^#/, '')}`;
      proof.addEventListener('click', () => {
        if (dialog.open) {
          returnFocus = false;
          dialog.close();
        }
      });
      detail.append(proof);
      const sourceButtons = element('div', 'dependency-source-buttons');
      node.sources.forEach(key => {
        if (!Object.prototype.hasOwnProperty.call(sources, key)) return;
        const source = sources[key];
        if (!source || typeof source.name !== 'string') return;
        const button = element('button', 'lean-button');
        button.type = 'button';
        button.dataset.source = key;
        button.setAttribute('aria-label', `Open Lean source: ${source.name}`);
        button.title = source.name;
        const check = element('span', 'dependency-source-check', '✓');
        check.setAttribute('aria-hidden', 'true');
        const label = node.sources.length > 1 ? ` Lean · ${key.replace(/-/g, ' ')}` : ' Lean source';
        button.append(check, document.createTextNode(label));
        sourceButtons.append(button);
      });
      if (sourceButtons.childNodes.length) detail.append(sourceButtons);
      relatedResults('Immediate prerequisites', upstream.get(node.id));
      relatedResults('Used to prove', downstream.get(node.id));
    }

    function centerNode(id) {
      const group = nodeGroups.find(node => node.dataset.node === id);
      if (!group) return;
      const nodeRect = group.getBoundingClientRect();
      const viewportRect = viewport.getBoundingClientRect();
      viewport.scrollTo({
        left: Math.max(0, viewport.scrollLeft + nodeRect.left - viewportRect.left -
          viewport.clientLeft - (viewport.clientWidth - nodeRect.width) / 2),
        top: Math.max(0, viewport.scrollTop + nodeRect.top - viewportRect.top -
          viewport.clientTop - (viewport.clientHeight - nodeRect.height) / 2),
        behavior: 'instant'
      });
    }

    function selectNode(id, moveFocus = false, center = false) {
      const node = nodes.get(id);
      if (!node) return;
      const before = transitive(id, upstream);
      const after = transitive(id, downstream);
      clearHighlight();
      nodeGroups.forEach(group => {
        const current = group.dataset.node;
        const selected = current === id;
        group.classList.toggle('is-selected', selected);
        group.classList.toggle('is-upstream', before.has(current));
        group.classList.toggle('is-downstream', after.has(current));
        group.classList.toggle('is-muted', !selected && !before.has(current) && !after.has(current));
        group.setAttribute('aria-pressed', String(selected));
      });
      const isBefore = current => current === id || before.has(current);
      const isAfter = current => current === id || after.has(current);
      edgeGroups.forEach(group => {
        const { from, to } = group.dataset;
        const precedes = isBefore(from) && isBefore(to);
        const follows = isAfter(from) && isAfter(to);
        group.classList.toggle('is-upstream', precedes);
        group.classList.toggle('is-downstream', follows);
        group.classList.toggle('is-selected', from === id || to === id);
        group.classList.toggle('is-muted', !precedes && !follows);
      });
      select.value = id;
      clear.disabled = false;
      showDetail(node);
      announce(`${node.title}. ${before.size} transitive prerequisites; ${after.size} dependent results.`);
      if (moveFocus) {
        const title = detail.querySelector('h4');
        title.tabIndex = -1;
        title.focus({ preventScroll: true });
      }
      if (center) centerNode(id);
    }

    const stageTitles = new Map((Array.isArray(graph.stages) ? graph.stages : [])
      .map(stage => [stage.id, stage.title]));
    const stages = new Map();
    graph.nodes.forEach(node => {
      const stage = typeof node.stage === 'string' && node.stage ? node.stage : 'Proof';
      if (!stages.has(stage)) {
        const group = element('optgroup');
        group.label = stageTitles.get(stage) || stage;
        stages.set(stage, group);
        select.append(group);
      }
      const option = element('option', '', node.title);
      option.value = node.id;
      stages.get(stage).append(option);
    });
    nodeGroups.forEach(group => {
      const node = nodes.get(group.dataset.node);
      if (!node) return;
      group.setAttribute('role', 'button');
      group.setAttribute('tabindex', '0');
      group.setAttribute('aria-pressed', 'false');
      if (!group.hasAttribute('aria-label')) group.setAttribute('aria-label', node.title);
      group.addEventListener('click', () => selectNode(node.id));
      group.addEventListener('keydown', event => {
        if (event.key === 'Enter' || event.key === ' ') {
          event.preventDefault();
          if (!event.repeat) selectNode(node.id);
        }
      });
    });
    select.addEventListener('change', () => {
      if (select.value) selectNode(select.value, false, true);
      else clearSelection();
    });
    function clearSelection() {
      clearHighlight();
      select.value = '';
      clear.disabled = true;
      resetDetail();
      announce('All proof dependencies are visible. Choose a result to inspect its connections.');
    }
    clear.addEventListener('click', clearSelection);
    select.disabled = false;
    clearSelection();
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', initialize, { once: true });
  } else {
    initialize();
  }
})();
