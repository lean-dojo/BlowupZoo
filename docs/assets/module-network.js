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
    if (!response.ok) throw new Error('Module archive unavailable');
    return response.json();
  }

  async function initialize() {
    const find = id => document.getElementById(id);
    const figure = find('lean-module-network');
    if (!figure || figure.dataset.initialized) return;
    figure.dataset.initialized = 'true';
    const ids = ['home', 'workspace', 'play', 'reset', 'layer', 'layer-value',
      'search', 'select', 'zoom-in', 'zoom-out', 'fit', 'expand', 'viewport',
      'canvas', 'detail', 'status', 'count'];
    const controls = Object.fromEntries(ids.map(id => [id, find('module-network-' + id)]));
    const status = controls.status;
    function announce(message, error = false) {
      if (!status) return;
      status.textContent = message;
      status.classList.toggle('sr-only', !error);
      status.classList.toggle('module-network-error', error);
    }
    if (Object.values(controls).some(node => !node)) {
      announce('The module network controls could not be initialized. The static figure remains available.', true);
      return;
    }
    const { home, workspace, play, reset, layer, search, select, viewport,
      canvas, detail, expand } = controls;
    const interactive = [play, reset, layer, search, select, controls['zoom-in'],
      controls['zoom-out'], controls.fit, expand];
    interactive.forEach(node => { node.disabled = true; });
    const context = canvas.getContext('2d');
    if (!context) {
      announce('Canvas rendering is unavailable. Please use the static module-network figure.', true);
      return;
    }
    announce('Loading the pinned module imports…');
    const [networkResult, sourceResult] = await Promise.allSettled([
      loadJSON('assets/module-network.json'), loadJSON('assets/sources.json')
    ]);
    if (networkResult.status !== 'fulfilled') {
      announce('The module imports could not be loaded. The static figure remains available; reload to try again.', true);
      return;
    }
    const graph = networkResult.value;
    const validNode = node => node && typeof node.id === 'string' && node.id &&
      typeof node.name === 'string' && typeof node.path === 'string' &&
      typeof node.category === 'string' && Number.isInteger(node.depth) && node.depth >= 0 &&
      Number.isFinite(node.x) && Number.isFinite(node.y) &&
      Array.isArray(node.paperLinks) && node.paperLinks.every(link => link &&
        typeof link.id === 'string' && typeof link.title === 'string') &&
      Array.isArray(node.sources) && node.sources.every(key => typeof key === 'string');
    if (!graph || !Array.isArray(graph.nodes) || !graph.nodes.length ||
        !Array.isArray(graph.edges) || !graph.summary ||
        !Array.isArray(graph.summary.categories) || typeof graph.root !== 'string' ||
        !/^[a-f\d]{40}$/i.test(graph.sourceCommit || '') || !graph.nodes.every(validNode)) {
      announce('The module data could not be read. The static figure remains available.', true);
      return;
    }
    const nodes = new Map(graph.nodes.map(node => [node.id, node]));
    if (nodes.size !== graph.nodes.length || !nodes.has(graph.root) || graph.edges.some(edge =>
      !Array.isArray(edge) || edge.length !== 2 || !nodes.has(edge[0]) || !nodes.has(edge[1]) ||
      nodes.get(edge[0]).depth >= nodes.get(edge[1]).depth)) {
      announce('The import data contain invalid dependency layers. The static figure remains available.', true);
      return;
    }
    const sourcesAvailable = sourceResult.status === 'fulfilled' && sourceResult.value &&
      typeof sourceResult.value === 'object' && !Array.isArray(sourceResult.value);
    const sources = sourcesAvailable ? sourceResult.value : {};
    const categories = new Map(graph.summary.categories.filter(category => category &&
      typeof category.id === 'string').map(category => [category.id, category]));
    const imports = new Map(graph.nodes.map(node => [node.id, new Set()]));
    const dependents = new Map(graph.nodes.map(node => [node.id, new Set()]));
    const edges = graph.edges.map(([from, to]) => {
      imports.get(to).add(from);
      dependents.get(from).add(to);
      return [nodes.get(from), nodes.get(to)];
    });
    const ordered = [...graph.nodes].sort((a, b) => a.name.localeCompare(b.name));
    const maxDepth = graph.nodes.reduce((maximum, node) => Math.max(maximum, node.depth), 0);
    const bounds = graph.nodes.reduce((box, node) => ({
      left: Math.min(box.left, node.x), right: Math.max(box.right, node.x),
      top: Math.min(box.top, node.y), bottom: Math.max(box.bottom, node.y)
    }), { left: Infinity, right: -Infinity, top: Infinity, bottom: -Infinity });
    const motion = matchMedia('(prefers-reduced-motion: reduce)');
    let currentLayer = maxDepth;
    let visibleNodes = graph.nodes;
    let selected = null;
    let neighbors = new Set();
    let matches = ordered;
    let width = 0, height = 0, ratio = 1;
    let centerX = 0, centerY = 0, scale = 1, fitScale = 1;
    let fitted = true;
    let frame = null;
    let playing = false;
    let startedAt = 0;
    let onScreen = true;
    let dragging = null;
    let dialog;

    function canDraw() { return !document.hidden && (onScreen || (dialog && dialog.open)); }
    function requestDraw() {
      if (frame === null && canDraw()) frame = requestAnimationFrame(drawFrame);
    }
    function point(node) {
      return { x: (node.x - centerX) * scale + width / 2,
        y: (node.y - centerY) * scale + height / 2 };
    }
    function updateZoomButtons() {
      controls['zoom-in'].disabled = scale >= fitScale * 80;
      controls['zoom-out'].disabled = scale <= fitScale * 0.5;
    }
    function fitGraph() {
      fitScale = Math.min(Math.max(1, width - 60) / Math.max(1, bounds.right - bounds.left),
        Math.max(1, height - 60) / Math.max(1, bounds.bottom - bounds.top));
      centerX = (bounds.left + bounds.right) / 2;
      centerY = (bounds.top + bounds.bottom) / 2;
      scale = fitScale;
      fitted = true;
      updateZoomButtons();
      requestDraw();
    }
    function resize() {
      width = Math.max(1, viewport.clientWidth);
      height = Math.max(1, viewport.clientHeight);
      ratio = Math.max(1, Math.min(3, window.devicePixelRatio || 1));
      // Assigning either backing dimension clears the bitmap, even when its
      // value is unchanged (including during viewport changes for screenshots).
      const pixelWidth = Math.round(width * ratio), pixelHeight = Math.round(height * ratio);
      if (canvas.width !== pixelWidth) canvas.width = pixelWidth;
      if (canvas.height !== pixelHeight) canvas.height = pixelHeight;
      if (fitted) fitGraph();
      else requestDraw();
    }
    function setLayer(value) {
      currentLayer = Math.min(maxDepth, Math.max(0, Math.round(Number(value) || 0)));
      layer.value = String(currentLayer);
      layer.setAttribute('aria-valuetext', `Dependency layer ${currentLayer+1} of ${maxDepth+1}`);
      controls['layer-value'].value = `${currentLayer+1} / ${maxDepth+1}`;
      visibleNodes = graph.nodes.filter(node => node.depth <= currentLayer);
      controls.count.textContent = `${visibleNodes.length.toLocaleString()} of ${graph.nodes.length.toLocaleString()} modules visible`;
      if (selected && nodes.get(selected).depth > currentLayer) clearSelection();
      requestDraw();
    }
    function updatePlayButton() {
      play.textContent = motion.matches ? 'Next layer' : (playing ? 'Pause' : 'Play layers');
      play.setAttribute('aria-label', motion.matches ? 'Show the next dependency layer' :
        (playing ? 'Pause the dependency-layer reveal' : 'Reveal dependency layers over twelve seconds'));
      play.setAttribute('aria-pressed', String(playing));
      play.disabled = maxDepth === 0;
    }
    function stopPlaying() {
      playing = false;
      updatePlayButton();
    }
    function drawFrame(now) {
      frame = null;
      if (!canDraw()) return;
      if (playing) {
        const fraction = Math.min(1, (now - startedAt) / 12000);
        const next = Math.floor(fraction * maxDepth);
        if (next !== currentLayer) setLayer(next);
        if (fraction === 1) stopPlaying();
      }
      context.setTransform(ratio, 0, 0, ratio, 0, 0);
      context.clearRect(0, 0, width, height);
      const ink = getComputedStyle(figure).color || '#34483e';
      // Draw ambient edges first; highlighted one-hop edges stay readable above them.
      for (const direction of ['ambient', 'imports', 'dependents']) {
        context.beginPath();
        for (const [from, to] of edges) {
          if (from.depth > currentLayer || to.depth > currentLayer) continue;
          const kind = selected && to.id === selected ? 'imports' :
            (selected && from.id === selected ? 'dependents' : 'ambient');
          if (kind !== direction) continue;
          const a = point(from), b = point(to);
          if ((a.x < 0 && b.x < 0) || (a.x > width && b.x > width) ||
              (a.y < 0 && b.y < 0) || (a.y > height && b.y > height)) continue;
          context.moveTo(a.x, a.y);
          const control = point({x:(from.x+to.x)*0.36,y:(from.y+to.y)*0.36});
          context.quadraticCurveTo(control.x,control.y,b.x,b.y);
        }
        context.globalAlpha = direction === 'ambient' ? (selected ? 0.035 : 0.12) : 0.85;
        context.strokeStyle = direction === 'imports' ? '#527fa5' :
          (direction === 'dependents' ? '#4c9564' : ink);
        context.lineWidth = direction === 'ambient' ? 0.65 : 1.3;
        context.stroke();
      }
      for (const node of visibleNodes) {
        if (node.id === selected) continue;
        const p = point(node);
        if (p.x < -8 || p.y < -8 || p.x > width + 8 || p.y > height + 8) continue;
        const category = categories.get(node.category);
        context.globalAlpha = selected && !neighbors.has(node.id) ? 0.24 : 0.95;
        context.fillStyle = category && typeof category.color === 'string' ? category.color : '#6a8c75';
        context.beginPath();
        context.arc(p.x, p.y, neighbors.has(node.id) ? 3.5 : 2.1, 0, 2 * Math.PI);
        context.fill();
      }
      if (selected) {
        const p = point(nodes.get(selected));
        context.globalAlpha = 1;
        context.fillStyle = ink;
        context.beginPath(); context.arc(p.x, p.y, 5, 0, 2 * Math.PI); context.fill();
        context.strokeStyle = ink;
        context.lineWidth = 1.3;
        context.beginPath(); context.arc(p.x, p.y, 8, 0, 2 * Math.PI); context.stroke();
      }
      context.globalAlpha = 1;
      if (playing) requestDraw();
    }

    function closeExpanded(returnFocus = true) {
      if (!dialog.open) return;
      dialog.dataset.returnFocus = String(returnFocus);
      dialog.close();
      restoreWorkspace();
    }
    function paperLink(link) {
      const id = link.id.replace(/^#/, '');
      if (!find(id)) return null;
      const anchor = element('a', '', link.title);
      anchor.href = '#' + encodeURIComponent(id);
      anchor.addEventListener('click', () => closeExpanded(false));
      return anchor;
    }
    function related(title, adjacent) {
      const group = element('section', 'module-network-adjacent');
      group.append(element('h5', '', `${title} (${adjacent.size})`));
      if (!adjacent.size) group.append(element('p', 'module-network-empty', 'None in this module network.'));
      else {
        const list = element('ul');
        ordered.filter(node => adjacent.has(node.id)).forEach(node => {
          const item = element('li');
          const button = element('button', '', node.name);
          button.type = 'button';
          button.addEventListener('click', () => chooseNode(node.id, true));
          item.append(button); list.append(item);
        });
        group.append(list);
      }
      detail.append(group);
    }
    function showDetail(node) {
      detail.replaceChildren();
      detail.hidden = false;
      const heading = element('h4', 'module-network-heading', node.name);
      heading.tabIndex = -1;
      detail.append(heading);
      const category = categories.get(node.category);
      detail.append(element('p', 'module-network-meta',
        `${category ? category.title : node.category} · dependency layer ${node.depth+1}`));
      const moduleLink = element('a', 'module-network-module-link', 'Open the pinned Lean module ↗');
      moduleLink.href = node.url || `https://github.com/lean-dojo/LeanPDE/blob/${graph.sourceCommit}/${node.path.split('/').map(encodeURIComponent).join('/')}`;
      moduleLink.target = '_blank'; moduleLink.rel = 'noreferrer';
      detail.append(moduleLink);
      const links = element('div', 'module-network-links');
      node.paperLinks.forEach(link => { const anchor = paperLink(link); if (anchor) links.append(anchor); });
      node.sources.forEach(key => {
        if (!Object.prototype.hasOwnProperty.call(sources, key)) return;
        const source = sources[key];
        if (!source || typeof source.name !== 'string') return;
        const button = element('button', 'lean-button');
        button.type = 'button'; button.dataset.source = key;
        button.setAttribute('aria-label', `Read Lean source: ${source.name}`);
        const check = element('span', 'lean-check', '✓');
        check.setAttribute('aria-hidden', 'true');
        button.append(check, document.createTextNode(' Lean ↗ ' + source.name));
        links.append(button);
      });
      if (links.childNodes.length) detail.append(links);
      related('Immediate local imports', imports.get(node.id));
      related('Immediate local dependents', dependents.get(node.id));
    }
    function populateOptions() {
      const query = search.value.trim().toLocaleLowerCase();
      matches = ordered.filter(node => node.name.toLocaleLowerCase().includes(query));
      select.replaceChildren();
      const placeholder = element('option', '', query ? `${matches.length} matching modules` : 'Choose a module');
      placeholder.value = ''; select.append(placeholder);
      matches.forEach(node => {
        const option = element('option', '', node.name);
        option.value = node.id; select.append(option);
      });
      select.value = matches.some(node => node.id === selected) ? selected : '';
    }
    function chooseNode(id, moveFocus = false) {
      const node = nodes.get(id);
      if (!node) return;
      stopPlaying();
      if (node.depth > currentLayer) setLayer(node.depth);
      selected = id;
      neighbors = new Set([...imports.get(id), ...dependents.get(id)]);
      // Adjacent/canvas choices can be outside the current search results.
      if (!matches.some(match => match.id === id)) { search.value = ''; populateOptions(); }
      select.value = id;
      centerX = node.x; centerY = node.y; fitted = false;
      showDetail(node); requestDraw();
      announce(`${node.name}. ${imports.get(id).size} immediate local imports and ${dependents.get(id).size} immediate local dependents.`);
      if (moveFocus) detail.querySelector('h4').focus({ preventScroll: true });
    }
    function clearSelection() {
      selected = null; neighbors = new Set(); select.value = '';
      detail.replaceChildren();
      detail.hidden = true;
    }
    function zoomBy(factor, atX = width / 2, atY = height / 2) {
      const oldScale = scale;
      scale = Math.min(fitScale * 80, Math.max(fitScale * 0.5, scale * factor));
      centerX += (atX - width / 2) * (1 / oldScale - 1 / scale);
      centerY += (atY - height / 2) * (1 / oldScale - 1 / scale);
      fitted = false; updateZoomButtons(); requestDraw();
    }
    function nearest(x, y) {
      let closest = null, distance = 12 * 12;
      for (const node of visibleNodes) {
        const p = point(node), squared = (p.x - x) ** 2 + (p.y - y) ** 2;
        if (squared < distance) { closest = node; distance = squared; }
      }
      return closest;
    }

    dialog = element('dialog', 'module-network-dialog');
    dialog.id = 'module-network-dialog';
    dialog.setAttribute('aria-labelledby', 'module-network-dialog-title');
    const header = element('div', 'dialog-top');
    const title = element('h2', '', 'Pinned Lean module imports');
    title.id = 'module-network-dialog-title';
    const close = element('button', 'module-network-dialog-close', 'Close expanded network');
    close.type = 'button'; header.append(title, close); dialog.append(header); document.body.append(dialog);
    function restoreWorkspace() {
      if (workspace.parentElement === home) return;
      home.append(workspace); expand.setAttribute('aria-expanded', 'false'); resize();
      if (dialog.dataset.returnFocus !== 'false') expand.focus({ preventScroll: true });
      delete dialog.dataset.returnFocus;
    }
    dialog.addEventListener('close', restoreWorkspace);
    close.addEventListener('click', () => closeExpanded());
    dialog.addEventListener('click', event => {
      if (event.target !== dialog) return;
      const rect = dialog.getBoundingClientRect();
      if (event.clientX < rect.left || event.clientX > rect.right ||
          event.clientY < rect.top || event.clientY > rect.bottom) closeExpanded();
    });
    expand.setAttribute('aria-haspopup', 'dialog');
    expand.setAttribute('aria-controls', dialog.id); expand.setAttribute('aria-expanded', 'false');
    expand.addEventListener('click', () => {
      if (dialog.open) return;
      if (typeof dialog.showModal !== 'function') {
        announce('Expanded view is unavailable. Please use the zoom controls.', true); return;
      }
      dialog.append(workspace); dialog.showModal(); expand.setAttribute('aria-expanded', 'true');
      fitted = true; resize(); close.focus();
    });
    window.addEventListener('beforeprint', () => { stopPlaying(); closeExpanded(false); });
    layer.min = '0'; layer.max = String(maxDepth); layer.step = '1';
    layer.addEventListener('input', () => { stopPlaying(); setLayer(layer.value); });
    play.addEventListener('click', () => {
      if (motion.matches) { stopPlaying(); setLayer(currentLayer === maxDepth ? 0 : currentLayer + 1); return; }
      if (playing) { stopPlaying(); return; }
      if (currentLayer === maxDepth) setLayer(0);
      playing = true; startedAt = performance.now() - currentLayer / maxDepth * 12000;
      updatePlayButton(); requestDraw();
    });
    reset.addEventListener('click', () => {
      stopPlaying(); search.value = ''; populateOptions(); clearSelection();
      setLayer(maxDepth); fitGraph(); announce('All dependency layers are visible.');
    });
    search.addEventListener('input', () => { populateOptions(); announce(`${matches.length} matching modules.`); });
    search.addEventListener('keydown', event => {
      if (event.key === 'Enter' && matches.length) { event.preventDefault(); chooseNode(matches[0].id, true); }
    });
    select.addEventListener('change', () => {
      if (select.value) chooseNode(select.value);
      else { clearSelection(); requestDraw(); }
    });
    controls['zoom-in'].addEventListener('click', () => zoomBy(1.4));
    controls['zoom-out'].addEventListener('click', () => zoomBy(1 / 1.4));
    controls.fit.addEventListener('click', fitGraph);
    canvas.style.touchAction = 'none';
    if (!canvas.hasAttribute('tabindex')) canvas.tabIndex = 0;
    canvas.addEventListener('pointerdown', event => {
      if (dragging || event.button !== 0) return;
      dragging = { id: event.pointerId, x: event.clientX, y: event.clientY,
        originX: centerX, originY: centerY, moved: false };
      canvas.setPointerCapture(event.pointerId);
    });
    canvas.addEventListener('pointermove', event => {
      if (!dragging) {
        const rect = canvas.getBoundingClientRect();
        const node = nearest(event.clientX - rect.left, event.clientY - rect.top);
        canvas.title = node ? node.name : ''; return;
      }
      if (event.pointerId !== dragging.id) return;
      const dx = event.clientX - dragging.x, dy = event.clientY - dragging.y;
      dragging.moved ||= Math.hypot(dx, dy) > 5;
      if (dragging.moved) {
        centerX = dragging.originX - dx / scale; centerY = dragging.originY - dy / scale;
        fitted = false; requestDraw();
      }
    });
    canvas.addEventListener('pointerup', event => {
      if (!dragging || event.pointerId !== dragging.id) return;
      const moved = dragging.moved; dragging = null;
      canvas.releasePointerCapture(event.pointerId);
      if (!moved) {
        const rect = canvas.getBoundingClientRect();
        const node = nearest(event.clientX - rect.left, event.clientY - rect.top);
        if (node) chooseNode(node.id);
      }
    });
    canvas.addEventListener('pointercancel', () => { dragging = null; });
    canvas.addEventListener('wheel', event => {
      if (!event.ctrlKey) return;
      event.preventDefault();
      const rect = canvas.getBoundingClientRect();
      zoomBy(Math.exp(-Math.max(-200, Math.min(200, event.deltaY)) * 0.003),
        event.clientX - rect.left, event.clientY - rect.top);
    }, { passive: false });
    canvas.addEventListener('keydown', event => {
      const delta = { ArrowLeft: [-40, 0], ArrowRight: [40, 0], ArrowUp: [0, -40], ArrowDown: [0, 40] }[event.key];
      if (!delta) return;
      event.preventDefault(); centerX += delta[0] / scale; centerY += delta[1] / scale;
      fitted = false; requestDraw();
    });
    const motionChanged = () => { stopPlaying(); updatePlayButton(); };
    if (motion.addEventListener) motion.addEventListener('change', motionChanged);
    else if (motion.addListener) motion.addListener(motionChanged);
    document.addEventListener('visibilitychange', () => {
      if (document.hidden) {
        stopPlaying(); if (frame !== null) cancelAnimationFrame(frame); frame = null;
      } else { resize(); requestDraw(); }
    });
    if (typeof IntersectionObserver === 'function') new IntersectionObserver(entries => {
      onScreen = entries[0].isIntersecting;
      if (!onScreen && !dialog.open) {
        stopPlaying(); if (frame !== null) cancelAnimationFrame(frame); frame = null;
      } else requestDraw();
    }).observe(viewport);
    if (typeof ResizeObserver === 'function') new ResizeObserver(resize).observe(viewport);
    window.addEventListener('resize', resize, { passive: true });
    new MutationObserver(requestDraw).observe(document.documentElement,
      { attributes: true, attributeFilter: ['data-theme'] });
    interactive.forEach(node => { node.disabled = false; });
    populateOptions(); clearSelection(); setLayer(maxDepth); updatePlayButton(); resize();
    announce(sourcesAvailable ? 'Pinned module imports loaded. All dependency layers are visible.' :
      'Pinned module imports loaded. Declaration excerpts are unavailable; pinned module links still work.', !sourcesAvailable);
  }

  function start() {
    initialize().catch(() => {
      const status = document.getElementById('module-network-status');
      if (status) {
        status.classList.remove('sr-only'); status.classList.add('module-network-error');
        status.textContent = 'The interactive module network could not be initialized. Please use the static figure.';
      }
    });
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', start, { once: true });
  else start();
})();
