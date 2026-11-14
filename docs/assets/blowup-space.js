(() => {
  'use strict';

  function initialize() {
    const section = document.getElementById('blowup-visualization');
    const canvas = document.getElementById('blowup-space-canvas');
    if (!section || !canvas || canvas.dataset.initialized) return;
    canvas.dataset.initialized = 'true';
    const find = id => document.getElementById(id);
    const profilesView = find('blowup-profiles-view');
    const spaceView = find('blowup-space-view');
    const profilesButton = find('blowup-view-profiles');
    const spaceButton = find('blowup-view-space');
    const physicalButton = find('blowup-space-physical');
    const rescaledButton = find('blowup-space-rescaled');
    const rotateButton = find('blowup-space-rotate');
    const resetButton = find('blowup-space-reset');
    const range = find('blowup-time');
    const summary = find('blowup-space-summary');
    const status = find('blowup-space-status');
    const description = find('blowup-space-description');
    const controls = [physicalButton, rescaledButton, rotateButton, resetButton];
    if ([profilesView, spaceView, profilesButton, spaceButton, range, summary,
      status, description, ...controls].some(node => !node)) return;
    profilesView.hidden = true;
    spaceView.hidden = false;
    profilesButton.setAttribute('aria-pressed', 'false');
    spaceButton.setAttribute('aria-pressed', 'true');
    const context = canvas.getContext('2d');
    if (!context) {
      status.textContent = 'The interactive scene is unavailable. Open the static space-time figure below.';
      controls.forEach(button => { button.disabled = true; });
      spaceButton.addEventListener('click', () => {
        profilesView.hidden = true;
        spaceView.hidden = false;
        profilesButton.setAttribute('aria-pressed', 'false');
        spaceButton.setAttribute('aria-pressed', 'true');
      });
      profilesButton.addEventListener('click', () => {
        profilesView.hidden = false;
        spaceView.hidden = true;
        profilesButton.setAttribute('aria-pressed', 'true');
        spaceButton.setAttribute('aria-pressed', 'false');
      });
      return;
    }

    const maxTime = Math.min(7 / 8, Number(range.max) / 100 || 7 / 8);
    const motion = window.matchMedia('(prefers-reduced-motion: reduce)');
    const initialYaw = -0.46;
    const initialPitch = 0.38;
    let yaw = initialYaw;
    let pitch = initialPitch;
    let mode = 'physical';
    let selectedTime = Math.min(maxTime, Math.max(0, Number(range.value) / 100 || 0));
    let points = null;
    let peak = null;
    let rotating = false;
    let animation = null;
    let previousFrame = null;
    let drag = null;
    let width = 0;
    let height = 0;
    let colors = {};
    controls.forEach(button => { button.disabled = true; });
    const sliceTimes = [...new Set(Array.from({ length: 13 }, (_, k) => maxTime * k / 12)
      .concat([0, 0.25, 0.5, 0.75, maxTime]).filter(s => s <= maxTime))].sort((a, b) => a - b);

    function readColors() {
      const style = getComputedStyle(section);
      const color = (name, fallback) => style.getPropertyValue(name).trim() || fallback;
      colors = {
        ink: color('--ink', '#252723'), muted: color('--muted', '#6e716a'),
        grid: color('--line', '#dfdfd8'), curve: color('--green', '#285c48'),
        point: color('--viz-accent', '#b76b3d'), paper: color('--paper', '#fff')
      };
    }

    function isVisible() {
      if (spaceView.hidden || document.hidden) return false;
      const rect = canvas.getBoundingClientRect();
      return rect.width > 0 && rect.bottom > 0 && rect.top < window.innerHeight;
    }

    function updateRotationButton() {
      rotateButton.textContent = rotating ? 'Pause rotation' : 'Rotate';
      rotateButton.setAttribute('aria-pressed', String(rotating));
      rotateButton.disabled = !points || motion.matches;
      rotateButton.title = motion.matches
        ? 'Reduced motion is enabled. Drag the scene or use the arrow keys to turn it.'
        : 'Start or pause slow rotation.';
    }

    function stopRotation() {
      rotating = false;
      if (animation !== null) window.cancelAnimationFrame(animation);
      animation = null;
      previousFrame = null;
      updateRotationButton();
    }

    function updateDescription() {
      const percent = (selectedTime * 100).toFixed(1).replace(/\.0$/, '');
      const factor = 1 / (1 - selectedTime);
      summary.textContent = mode === 'physical'
        ? `Physical coordinates · t/T = ${percent}% · width and height factor ${factor.toFixed(2)}`
        : `Rescaled coordinates · t/T = ${percent}% · the reference shape is unchanged`;
      const axes = mode === 'physical'
        ? 'Axes: physical position x, physical time s=t/T, and reconstructed vorticity.'
        : 'Axes: normalized position y, physical time s=t/T, and stored profile p(y).';
      description.textContent = `${axes} Faint curves show time slices from zero to seven eighths ` +
        `of the illustrative lifetime. The strong curve marks ${percent}% and its dot marks the ` +
        'positive peak. The origin stays zero. This is an illustrative constant-rate reconstruction, ' +
        'not a computed PDE trajectory.';
      canvas.setAttribute('aria-label', `${mode === 'physical' ? 'Physical' : 'Rescaled'} ` +
        `space-time reference slices, selected time ${percent} percent of T. ` +
        'Use arrow keys to rotate and Home to reset the view.');
    }

    function draw() {
      if (!points || !width || !height || spaceView.hidden) return;
      const xLimit = mode === 'physical' ? 84 : 10.5;
      const zLimit = mode === 'physical' ? 26 : 3.3;
      // Axis display proportions respond to the viewport, never to the selected time.
      const horizontalAspect = Math.max(1, Math.min(2, width / height * 1.15));
      const verticalAspect = width < 450 ? 1.35 : 1;
      const cy = Math.cos(yaw), sy = Math.sin(yaw);
      const cp = Math.cos(pitch), sp = Math.sin(pitch);
      function rotate(x, s, z) {
        const xx = x / xLimit * horizontalAspect;
        const yy = (s / maxTime - 0.5) * 1.65;
        const zz = z / zLimit * verticalAspect;
        const rx = cy * xx - sy * yy;
        const ry = sy * xx + cy * yy;
        return [rx, ry * sp - zz * cp, ry * cp + zz * sp];
      }
      // Fit the drawn floor, vertical axis, and the whole model family. Empty upper
      // box corners otherwise waste much of the canvas. These bounds are independent
      // of the slider, so moving through time does not zoom or reframe the scene.
      const bounds = [];
      for (const x of [-xLimit, xLimit]) for (const s of [0, maxTime]) {
        bounds.push(rotate(x, s, -zLimit));
      }
      bounds.push(rotate(-xLimit, 0, zLimit));
      const origin = rotate(0, 0, 0);
      const lastOrigin = rotate(0, maxTime, 0);
      const timeSlopes = [0, 1].map(axis => (lastOrigin[axis] - origin[axis]) / maxTime);
      points.forEach(([x, value]) => {
        const first = rotate(x, 0, value);
        const lastFactor = mode === 'physical' ? 1 / (1 - maxTime) : 1;
        bounds.push(first, rotate(x * lastFactor, maxTime, value * lastFactor));
        if (mode !== 'physical') return;
        // Each projected coordinate is K/(1-s) + C*s + D. Its only possible
        // interior extremum is s=1-sqrt(-K/C); include it when it is in the domain.
        [0, 1].forEach(axis => {
          const k = first[axis] - origin[axis];
          const c = timeSlopes[axis];
          if (k * c >= 0 || c === 0) return;
          const s = 1 - Math.sqrt(-k / c);
          if (s > 0 && s < maxTime) {
            const factor = 1 / (1 - s);
            bounds.push(rotate(x * factor, s, value * factor));
          }
        });
      });
      const xs = bounds.map(p => p[0]), ys = bounds.map(p => p[1]);
      const left = Math.min(...xs), right = Math.max(...xs);
      const top = Math.min(...ys), bottom = Math.max(...ys);
      const sidePadding = width < 450 ? 72 : 92;
      const scale = Math.min((width - sidePadding) / (right - left),
        (height - 84) / (bottom - top));
      const offsetX = width / 2 - scale * (left + right) / 2;
      const offsetY = height / 2 - scale * (top + bottom) / 2;
      function project(x, s, z) {
        const p = rotate(x, s, z);
        return [offsetX + p[0] * scale, offsetY + p[1] * scale, p[2]];
      }
      function line(a, b, color, thickness = 1, alpha = 1, dash = []) {
        context.beginPath();
        context.moveTo(...project(...a).slice(0, 2));
        context.lineTo(...project(...b).slice(0, 2));
        context.strokeStyle = color;
        context.lineWidth = thickness;
        context.globalAlpha = alpha;
        context.setLineDash(dash);
        context.stroke();
        context.setLineDash([]);
        context.globalAlpha = 1;
      }
      function text(value, point, dx = 0, dy = 0, align = 'center') {
        const projected = project(...point);
        context.fillStyle = colors.muted;
        context.font = '12px system-ui, sans-serif';
        context.textAlign = align;
        context.textBaseline = 'middle';
        const textWidth = context.measureText(value).width;
        const leftMargin = align === 'left' ? 5 : align === 'right' ? textWidth + 5 : textWidth / 2 + 5;
        const rightMargin = align === 'right' ? 5 : align === 'left' ? textWidth + 5 : textWidth / 2 + 5;
        context.fillText(value,
          Math.max(leftMargin, Math.min(width - rightMargin, projected[0] + dx)),
          Math.max(14, Math.min(height - 37, projected[1] + dy)));
      }
      context.clearRect(0, 0, width, height);
      context.lineJoin = 'round';
      context.lineCap = 'round';
      const xTicks = mode === 'physical'
        ? (width < 450 ? [-80, 0, 80] : [-80, -40, 0, 40, 80])
        : (width < 450 ? [-10, 0, 10] : [-10, -5, 0, 5, 10]);
      for (const x of xTicks) {
        line([x, 0, -zLimit], [x, maxTime, -zLimit], colors.grid);
        text(String(x).replace('-', '−'), [x, 0, -zLimit], 0, 13);
      }
      for (const s of [0, 0.25, 0.5, 0.75, maxTime]) {
        if (s > maxTime) continue;
        line([-xLimit, s, -zLimit], [xLimit, s, -zLimit], colors.grid);
        if (s === 0 || s === 0.5 || s === maxTime) {
          text(s === maxTime ? '7/8' : s === 0.5 ? '1/2' : '0',
            [xLimit, s, -zLimit], 9, 0, 'left');
        }
      }
      line([-xLimit, 0, -zLimit], [xLimit, 0, -zLimit], colors.muted);
      line([xLimit, 0, -zLimit], [xLimit, maxTime, -zLimit], colors.muted);
      line([-xLimit, 0, -zLimit], [-xLimit, 0, zLimit], colors.muted);
      for (const z of [-zLimit, 0, zLimit]) {
        const label = mode === 'physical' ? z : Number(z.toFixed(1));
        text(String(label).replace('-', '−'), [-xLimit, 0, z], -9, 0, 'right');
      }
      // The origin remains zero for every slice; a faint line records that constraint.
      line([0, 0, 0], [0, maxTime, 0], colors.muted, 1, 0.5, [3, 5]);
      const orderedTimes = sliceTimes.map(s => ({ s, depth: rotate(0, s, 0)[2] }))
        .sort((a, b) => a.depth - b.depth);
      function slice(s, selected) {
        const factor = mode === 'physical' ? 1 / (1 - s) : 1;
        context.beginPath();
        points.forEach(([x, value], index) => {
          const p = project(factor * x, s, factor * value);
          if (index) context.lineTo(p[0], p[1]);
          else context.moveTo(p[0], p[1]);
        });
        context.strokeStyle = colors.curve;
        context.globalAlpha = selected ? 1 : 0.23;
        context.lineWidth = selected ? 2.5 : 1;
        context.stroke();
        context.globalAlpha = 1;
      }
      orderedTimes.forEach(({ s }) => slice(s, false));
      slice(selectedTime, true);
      const factor = mode === 'physical' ? 1 / (1 - selectedTime) : 1;
      const dot = project(factor * peak[0], selectedTime, factor * peak[1]);
      context.beginPath();
      context.arc(dot[0], dot[1], 5, 0, Math.PI * 2);
      context.fillStyle = colors.point;
      context.fill();
      context.strokeStyle = colors.paper;
      context.lineWidth = 1.5;
      context.stroke();
      text(mode === 'physical' ? 'vorticity ωpic' : 'profile p(y)', [-xLimit, 0, zLimit], 0, -19);
      context.fillStyle = colors.ink;
      context.font = '12px system-ui, sans-serif';
      context.textAlign = 'left';
      context.fillText(mode === 'physical' ? 'x: physical position' : 'y: normalized position',
        10, height - 13);
      context.textAlign = 'right';
      context.fillText('s: time t/T', width - 10, height - 13);
    }

    function resize() {
      if (spaceView.hidden) return;
      const rect = canvas.getBoundingClientRect();
      if (!rect.width || !rect.height) return;
      width = rect.width;
      height = rect.height;
      const dpr = Math.min(window.devicePixelRatio || 1, 3);
      canvas.width = Math.round(width * dpr);
      canvas.height = Math.round(height * dpr);
      context.setTransform(dpr, 0, 0, dpr, 0, 0);
      draw();
    }

    function showView(space) {
      profilesView.hidden = space;
      spaceView.hidden = !space;
      profilesButton.setAttribute('aria-pressed', String(!space));
      spaceButton.setAttribute('aria-pressed', String(space));
      if (space) resize();
      else stopRotation();
    }
    profilesButton.addEventListener('click', () => showView(false));
    spaceButton.addEventListener('click', () => showView(true));
    function setMode(next) {
      mode = next;
      physicalButton.setAttribute('aria-pressed', String(mode === 'physical'));
      rescaledButton.setAttribute('aria-pressed', String(mode === 'rescaled'));
      updateDescription();
      draw();
    }
    physicalButton.addEventListener('click', () => setMode('physical'));
    rescaledButton.addEventListener('click', () => setMode('rescaled'));
    function resetView() {
      stopRotation();
      yaw = initialYaw;
      pitch = initialPitch;
      draw();
    }
    resetButton.addEventListener('click', resetView);
    function animate(timestamp) {
      animation = null;
      if (!rotating || !isVisible() || motion.matches) {
        stopRotation();
        return;
      }
      if (previousFrame !== null) yaw += Math.min(100, timestamp - previousFrame) * 0.00012;
      previousFrame = timestamp;
      draw();
      animation = window.requestAnimationFrame(animate);
    }
    rotateButton.addEventListener('click', () => {
      if (rotating) stopRotation();
      else if (points && isVisible() && !motion.matches) {
        rotating = true;
        previousFrame = null;
        updateRotationButton();
        animation = window.requestAnimationFrame(animate);
      }
    });
    canvas.addEventListener('pointerdown', event => {
      if (!points || (event.button !== undefined && event.button !== 0)) return;
      stopRotation();
      drag = { id: event.pointerId, x: event.clientX, y: event.clientY };
      canvas.focus({ preventScroll: true });
      canvas.setPointerCapture(event.pointerId);
      event.preventDefault();
    });
    canvas.addEventListener('pointermove', event => {
      if (!drag || drag.id !== event.pointerId) return;
      yaw += (event.clientX - drag.x) * 0.008;
      pitch = Math.min(1.35, Math.max(0.15, pitch + (event.clientY - drag.y) * 0.006));
      drag.x = event.clientX;
      drag.y = event.clientY;
      draw();
    });
    function endDrag(event) {
      if (drag && drag.id === event.pointerId) drag = null;
    }
    canvas.addEventListener('pointerup', endDrag);
    canvas.addEventListener('pointercancel', endDrag);
    canvas.addEventListener('lostpointercapture', () => { drag = null; });
    canvas.addEventListener('keydown', event => {
      if (!['ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown', 'Home'].includes(event.key)) return;
      event.preventDefault();
      stopRotation();
      if (event.key === 'Home') resetView();
      else {
        if (event.key === 'ArrowLeft') yaw -= 0.08;
        if (event.key === 'ArrowRight') yaw += 0.08;
        if (event.key === 'ArrowUp') pitch += 0.06;
        if (event.key === 'ArrowDown') pitch -= 0.06;
        pitch = Math.min(1.35, Math.max(0.15, pitch));
        draw();
      }
    });
    section.addEventListener('blowup-frame', event => {
      if (!event.detail || !Number.isFinite(event.detail.s)) return;
      selectedTime = Math.min(maxTime, Math.max(0, event.detail.s));
      updateDescription();
      if (!spaceView.hidden) draw();
    });
    document.addEventListener('visibilitychange', () => {
      if (document.hidden) stopRotation();
    });
    window.addEventListener('pagehide', stopRotation);
    window.addEventListener('beforeprint', stopRotation);
    if ('IntersectionObserver' in window) {
      const observer = new IntersectionObserver(entries => {
        if (!entries[entries.length - 1].isIntersecting) stopRotation();
      });
      observer.observe(canvas);
    }
    if ('ResizeObserver' in window) new ResizeObserver(resize).observe(canvas.parentElement);
    window.addEventListener('resize', resize, { passive: true });
    const themeObserver = new MutationObserver(() => {
      readColors();
      draw();
    });
    themeObserver.observe(document.documentElement, {
      attributes: true, attributeFilter: ['data-theme', 'style']
    });
    const motionChanged = () => {
      if (motion.matches) stopRotation();
      updateRotationButton();
    };
    if (motion.addEventListener) motion.addEventListener('change', motionChanged);
    else motion.addListener(motionChanged);
    readColors();
    updateDescription();
    fetch('assets/blowup-profile.json', { credentials: 'same-origin', mode: 'same-origin' })
      .then(response => {
        if (!response.ok) throw new Error('Profile unavailable');
        return response.json();
      }).then(data => {
        if (!Array.isArray(data.points) || data.points.length < 3 ||
            data.points.some(point => !Array.isArray(point) || point.length !== 2 ||
              point.some(value => typeof value !== 'number' || !Number.isFinite(value)))) {
          throw new Error('Invalid profile');
        }
        points = data.points.slice().sort((a, b) => a[0] - b[0]);
        peak = points.reduce((best, point) => point[1] > best[1] ? point : best, points[0]);
        controls.forEach(button => { button.disabled = false; });
        updateRotationButton();
        status.textContent = '';
        resize();
      }).catch(() => {
        stopRotation();
        status.textContent = 'Space-time samples could not be loaded. Use the static space-time figure below or reload the page.';
      });
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', initialize, { once: true });
  } else initialize();
})();
