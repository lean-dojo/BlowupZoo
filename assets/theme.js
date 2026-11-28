(() => {
  const key = 'blowupzoo-theme';
  const root = document.documentElement;
  const url = new URL(location.href);
  const requested = url.searchParams.get('theme');
  let button, logo, lightLogo;

  function apply(theme) {
    root.dataset.theme = theme;
    const dark = theme === 'dark';
    if (button) {
      button.textContent = dark ? '\u2600\uFE0E' : '\u263E';
      button.setAttribute('aria-pressed', String(dark));
      button.title = dark ? 'Switch to light mode' : 'Switch to dark mode';
    }
    if (logo) {
      const src = dark ? logo.dataset.darkSrc : lightLogo;
      if (logo.getAttribute('src') !== src) logo.setAttribute('src', src);
    }
  }

  let stored;
  try {
    stored = localStorage.getItem(key) || localStorage.getItem('proof-graph-theme') ||
      localStorage.getItem('blowupzoo-proof-theme');
  } catch { /* Use the default when storage is unavailable. */ }
  apply(requested === 'dark' || requested === 'light' ? requested : stored === 'dark' ? 'dark' : 'light');

  document.addEventListener('DOMContentLoaded', () => {
    logo = document.querySelector('img[data-dark-src]');
    lightLogo = logo?.getAttribute('src');
    const header = document.querySelector('.site-head');
    if (!header) return;
    button = document.createElement('button');
    button.className = 'theme-toggle';
    button.type = 'button';
    button.setAttribute('aria-label', 'Dark mode');
    apply(root.dataset.theme);
    header.appendChild(button);
    button.addEventListener('click', () => {
      const next = root.dataset.theme === 'dark' ? 'light' : 'dark';
      apply(next);
      try { localStorage.setItem(key, next); } catch { /* This page can still switch themes. */ }
      const current = new URL(location.href);
      if (current.searchParams.has('theme')) {
        current.searchParams.delete('theme');
        history.replaceState(history.state, '', current);
      }
    });
  });

  window.addEventListener('storage', (event) => {
    if (event.key === key) apply(event.newValue === 'dark' ? 'dark' : 'light');
  });
})();
