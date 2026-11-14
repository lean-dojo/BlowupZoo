(() => {
  'use strict';

  const SVG_NS = 'http://www.w3.org/2000/svg';
  const DURATION = 12000;
  const COLORS = {
    ink: 'var(--ink, #252723)',
    muted: 'var(--muted, #6e716a)',
    grid: 'var(--line, #dfdfd8)',
    curve: 'var(--green, #285c48)',
    point: 'var(--viz-accent, #b76b3d)',
    paper: 'var(--paper, #fff)'
  };

  function svgElement(name, attributes = {}, text) {
    const element = document.createElementNS(SVG_NS, name);
    Object.entries(attributes).forEach(([key, value]) => {
      element.setAttribute(key, String(value));
    });
    if (text !== undefined) element.textContent = text;
    return element;
  }

  function chart(svg, options) {
    const { height, xMin, xMax, yMin, yMax, xTicks, yTicks, xLabel, yLabel } = options;
    const box = { left: 62, right: 618, top: 26, bottom: height - 70 };
    const x = value => box.left + (value - xMin) / (xMax - xMin) * (box.right - box.left);
    const y = value => box.bottom - (value - yMin) / (yMax - yMin) * (box.bottom - box.top);
    const group = svgElement('g', {
      class: 'blowup-chart-content',
      'font-family': 'var(--ui, system-ui, sans-serif)',
      'font-size': 14,
      fill: COLORS.muted,
      'aria-hidden': 'true'
    });
    svg.append(group);
    svg.setAttribute('role', 'img');

    const clipId = `${svg.id}-plot-clip`;
    const defs = svgElement('defs');
    const clip = svgElement('clipPath', { id: clipId });
    clip.append(svgElement('rect', {
      x: box.left, y: box.top, width: box.right - box.left, height: box.bottom - box.top
    }));
    defs.append(clip);
    group.append(defs);

    xTicks.forEach(value => {
      group.append(svgElement('line', {
        x1: x(value), x2: x(value), y1: box.top, y2: box.bottom,
        stroke: value === 0 ? COLORS.muted : COLORS.grid,
        'stroke-width': value === 0 ? 1.2 : 1
      }));
      group.append(svgElement('text', {
        x: x(value), y: box.bottom + 23, 'text-anchor': 'middle'
      }, String(value).replace('-', '−')));
    });
    yTicks.forEach(value => {
      group.append(svgElement('line', {
        x1: box.left, x2: box.right, y1: y(value), y2: y(value),
        stroke: value === 0 ? COLORS.muted : COLORS.grid,
        'stroke-width': value === 0 ? 1.2 : 1
      }));
      group.append(svgElement('text', {
        x: box.left - 11, y: y(value) + 5, 'text-anchor': 'end'
      }, String(value).replace('-', '−')));
    });
    group.append(svgElement('text', {
      x: (box.left + box.right) / 2, y: height - 10,
      fill: COLORS.ink, 'text-anchor': 'middle'
    }, xLabel));
    group.append(svgElement('text', {
      x: box.left, y: 15, fill: COLORS.ink, 'font-size': 14
    }, yLabel));

    const plot = svgElement('g', { 'clip-path': `url(#${clipId})` });
    const path = svgElement('path', {
      fill: 'none', stroke: COLORS.curve, 'stroke-width': 2.5,
      'stroke-linejoin': 'round', 'stroke-linecap': 'round',
      'vector-effect': 'non-scaling-stroke'
    });
    const point = svgElement('circle', {
      r: 4.5, fill: COLORS.point, stroke: COLORS.paper, 'stroke-width': 1.5,
      'vector-effect': 'non-scaling-stroke'
    });
    plot.append(path, point);
    group.append(plot);

    const description = svgElement('desc', { id: `${svg.id}-current-description` });
    svg.append(description);
    const existingDescription = svg.getAttribute('aria-describedby');
    svg.setAttribute('aria-describedby',
      [existingDescription, description.id].filter(Boolean).join(' '));
    if (!svg.hasAttribute('aria-labelledby') && !svg.hasAttribute('aria-label')) {
      svg.setAttribute('aria-label', options.label);
    }

    return {
      path, point, description,
      project: points => points.map(([px, py], index) =>
        `${index === 0 ? 'M' : 'L'}${x(px).toFixed(2)},${y(py).toFixed(2)}`).join(' '),
      movePoint: (px, py) => {
        point.setAttribute('cx', String(x(px)));
        point.setAttribute('cy', String(y(py)));
      },
      x, y, group, plot, box
    };
  }

  async function initialize() {
    const section = document.getElementById('blowup-visualization');
    if (!section || section.dataset.blowupInitialized) return;
    section.dataset.blowupInitialized = 'true';
    const find = id => section.querySelector(`#${id}`);
    const range = find('blowup-time');
    const timeOutput = find('blowup-time-value');
    const lengthOutput = find('blowup-length');
    const amplitudeOutput = find('blowup-amplitude');
    const normalizedTimeOutput = find('blowup-normalized-time');
    const physicalSvg = find('blowup-physical');
    const normalizedSvg = find('blowup-normalized');
    const clockSvg = find('blowup-clock');
    const play = find('blowup-play');
    const reset = find('blowup-reset');
    const status = find('blowup-load-status');
    const required = [range, timeOutput, lengthOutput, amplitudeOutput,
      normalizedTimeOutput, physicalSvg, normalizedSvg, clockSvg, play, reset, status];
    if (required.some(element => !element)) {
      if (status) status.textContent = 'The profile controls could not be initialized.';
      return;
    }

    status.setAttribute('role', 'status');
    status.textContent = 'Loading the stored reference profile…';
    range.disabled = play.disabled = reset.disabled = true;
    const maxTime = Number(range.max) > 0 && Number(range.max) < 100
      ? Number(range.max) : 87.5;
    const timeStep = Number(range.step) > 0 ? Number(range.step) : 0.5;
    const displayedTime = value => (Math.round(value * 10) / 10).toFixed(1).replace(/\.0$/, '');
    let points;
    try {
      const response = await fetch('assets/blowup-profile.json', {
        credentials: 'same-origin', mode: 'same-origin'
      });
      if (!response.ok) throw new Error('Profile request failed');
      const data = await response.json();
      if (!Array.isArray(data.points) || data.points.length < 3 ||
          data.points.some(point => !Array.isArray(point) || point.length !== 2 ||
            !point.every(value => typeof value === 'number' && Number.isFinite(value)))) {
        throw new Error('Invalid reference profile');
      }
      points = data.points.slice().sort((a, b) => a[0] - b[0]);
      if (points.some((point, index) => index > 0 && point[0] <= points[index - 1][0])) {
        throw new Error('Duplicate profile coordinates');
      }
    } catch {
      status.textContent = 'The stored profile could not be loaded. Reload the page to try again.';
      return;
    }

    const physical = chart(physicalSvg, {
      height: 340, xMin: -84, xMax: 84, yMin: -26, yMax: 26,
      xTicks: [-80, -40, 0, 40, 80], yTicks: [-24, -12, 0, 12, 24],
      xLabel: 'Physical position x', yLabel: 'Illustrated vorticity ωpic',
      label: 'Expanding physical reference profile'
    });
    const normalized = chart(normalizedSvg, {
      height: 340, xMin: -10.5, xMax: 10.5, yMin: -3.3, yMax: 3.3,
      xTicks: [-10, -5, 0, 5, 10], yTicks: [-3, -1.5, 0, 1.5, 3],
      xLabel: 'Normalized position x / ℓ', yLabel: 'Stored profile p',
      label: 'Reference profile in normalized coordinates'
    });
    const clock = chart(clockSvg, {
      height: 235, xMin: 0, xMax: 3.5, yMin: 0, yMax: 1,
      xTicks: [0, 1, 2, 3], yTicks: [0, 0.25, 0.5, 0.75, 1],
      xLabel: 'Normalized time τ', yLabel: 'Physical time t / T',
      label: 'Physical time approaches its finite endpoint'
    });
    const clockPoints = Array.from({ length: 141 }, (_, index) => {
      const tau = index * 3.5 / 140;
      return [tau, 1 - Math.exp(-tau)];
    });
    clock.path.setAttribute('d', clock.project(clockPoints));
    clock.plot.insertBefore(svgElement('line', {
      x1: clock.box.left, x2: clock.box.right, y1: clock.y(1), y2: clock.y(1),
      stroke: COLORS.point, 'stroke-width': 1.2, 'stroke-dasharray': '5 4'
    }), clock.path);
    clock.group.append(svgElement('text', {
      x: clock.box.right, y: clock.y(1) - 8, 'text-anchor': 'end', fill: COLORS.point
    }, 't = T'));
    normalized.path.setAttribute('d', normalized.project(points));
    const peak = points.reduce((best, point) => point[1] > best[1]
      ? point : best, points[0]);
    normalized.movePoint(peak[0], peak[1]);
    normalized.description.textContent =
      'The stored odd reference shape is unchanged in normalized coordinates. ' +
      'The fixed dot marks its positive peak; dashed lines mark the support endpoints. ' +
      'The horizontal range is minus 10.5 to 10.5; the vertical range is minus 3.3 to 3.3.';

    function supportLines(target) {
      return [points[0][0], points[points.length - 1][0]].map(endpoint => {
        const line = svgElement('line', {
          x1: target.x(endpoint), x2: target.x(endpoint),
          y1: target.box.top, y2: target.box.bottom,
          stroke: COLORS.muted, 'stroke-width': 1.2, 'stroke-dasharray': '4 5',
          'vector-effect': 'non-scaling-stroke'
        });
        target.plot.insertBefore(line, target.path);
        return { line, endpoint };
      });
    }
    const physicalSupport = supportLines(physical);
    supportLines(normalized);

    const clockGuide = svgElement('path', {
      fill: 'none', stroke: COLORS.point, 'stroke-width': 1.5, 'stroke-dasharray': '4 5'
    });
    clock.group.insertBefore(clockGuide, clock.group.lastElementChild);
    const motion = window.matchMedia('(prefers-reduced-motion: reduce)');
    const initialRect = section.getBoundingClientRect();
    let inViewport = initialRect.bottom > 0 && initialRect.top < window.innerHeight;
    let current = 0;
    let playing = false;
    let frame = null;
    let startedAt = null;
    let startedFrom = 0;

    function updateButton() {
      play.textContent = playing ? 'Pause' : current >= maxTime ? 'Replay'
        : motion.matches ? 'Advance 10%' : 'Play';
      play.setAttribute('aria-pressed', String(playing));
      play.setAttribute('aria-label', play.textContent);
      play.title = motion.matches
        ? 'Reduced motion: advance once by ten percentage points.'
        : 'Play or pause the illustrative rescaling.';
    }

    function render(value) {
      current = Math.min(maxTime, Math.max(0, Number.isFinite(value) ? value : 0));
      const s = current / 100;
      const amplitudeScale = 1 - s;
      const length = 1 / amplitudeScale;
      const tau = -Math.log1p(-s);
      range.value = String(Math.min(maxTime, Math.round(current / timeStep) * timeStep));
      range.setAttribute('aria-valuetext', `${displayedTime(current)} percent of T`);
      timeOutput.textContent = `${displayedTime(current)}%`;
      lengthOutput.textContent = length.toFixed(2);
      amplitudeOutput.textContent = length.toFixed(2);
      normalizedTimeOutput.textContent = tau.toFixed(2);
      physical.path.setAttribute('d', physical.project(points.map(([x, y]) =>
        [length * x, length * y])));
      physical.movePoint(length * peak[0], length * peak[1]);
      physicalSupport.forEach(({ line, endpoint }) => {
        line.setAttribute('x1', String(physical.x(length * endpoint)));
        line.setAttribute('x2', String(physical.x(length * endpoint)));
      });
      physical.description.textContent =
        `At ${displayedTime(current)} percent of T, both the spatial width and ` +
        `vorticity amplitude are multiplied by ${length.toFixed(2)}. ` +
        'The dot follows the positive peak and dashed lines follow the support endpoints. ' +
        'The origin stays zero. The fixed axes show position minus 84 to 84 ' +
        'and vorticity minus 26 to 26.';
      clock.movePoint(tau, s);
      clockGuide.setAttribute('d',
        `M${clock.x(0)},${clock.y(s)}H${clock.x(tau)}V${clock.y(0)}`);
      clock.description.textContent =
        `Physical time is ${displayedTime(current)} percent of T; normalized time ` +
        `is ${tau.toFixed(2)}. The curve is t divided by T equals one minus exp of minus τ.`;
      updateButton();
      section.dispatchEvent(new CustomEvent('blowup-frame', { detail: { s, length, tau } }));
    }

    function pause() {
      playing = false;
      if (frame !== null) window.cancelAnimationFrame(frame);
      frame = null;
      startedAt = null;
      updateButton();
    }

    function tick(timestamp) {
      frame = null;
      if (!playing || document.hidden || !inViewport || motion.matches) {
        pause();
        return;
      }
      if (startedAt === null) startedAt = timestamp;
      render(startedFrom + (timestamp - startedAt) * maxTime / DURATION);
      if (current >= maxTime) pause();
      else frame = window.requestAnimationFrame(tick);
    }

    range.addEventListener('input', () => {
      pause();
      render(Number(range.value));
    });
    reset.addEventListener('click', () => {
      pause();
      render(0);
    });
    play.addEventListener('click', () => {
      if (playing) {
        pause();
        return;
      }
      if (motion.matches) {
        render(current >= maxTime ? 0 : Math.min(maxTime, current + 10));
        return;
      }
      if (document.hidden || !inViewport) return;
      if (current >= maxTime) render(0);
      playing = true;
      startedFrom = current;
      startedAt = null;
      updateButton();
      frame = window.requestAnimationFrame(tick);
    });
    document.addEventListener('visibilitychange', () => {
      if (document.hidden) pause();
    });
    window.addEventListener('pagehide', pause);
    if ('IntersectionObserver' in window) {
      const observer = new IntersectionObserver(entries => {
        const entry = entries[entries.length - 1];
        inViewport = entry.isIntersecting && entry.intersectionRatio > 0;
        if (!inViewport) pause();
      });
      observer.observe(section);
    } else {
      const checkViewport = () => {
        const rect = section.getBoundingClientRect();
        inViewport = rect.bottom > 0 && rect.top < window.innerHeight;
        if (!inViewport) pause();
      };
      window.addEventListener('scroll', checkViewport, { passive: true });
      window.addEventListener('resize', checkViewport, { passive: true });
    }
    const motionChanged = () => {
      if (motion.matches) pause();
      updateButton();
    };
    if (motion.addEventListener) motion.addEventListener('change', motionChanged);
    else motion.addListener(motionChanged);

    range.disabled = play.disabled = reset.disabled = false;
    render(Number(range.value));
    status.textContent = '';
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', initialize, { once: true });
  } else {
    initialize();
  }
})();
