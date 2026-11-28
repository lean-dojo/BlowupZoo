(() => {
  'use strict';
  if (!window.katex) return;
  const done = new WeakSet();
  function render(node) {
    if (done.has(node)) return;
    done.add(node);
    const output = document.createElement('span');
    try {
      katex.render(node.dataset.latex, output, {
        displayMode: node.dataset.display === 'true',
        strict: 'ignore',
        throwOnError: true
      });
      node.replaceChildren(...output.childNodes);
    } catch {
      // Preserve the site's static typesetting if KaTeX cannot parse this expression.
    }
  }
  // Long bibliographies keep their static typesetting until a formula is near the viewport.
  const lazy = document.querySelector('[data-lazy-math]') && 'IntersectionObserver' in window
    ? new IntersectionObserver(entries => {
      for (const entry of entries) {
        if (!entry.isIntersecting) continue;
        lazy.unobserve(entry.target);
        render(entry.target);
      }
    }, { rootMargin: '300px' }) : null;
  function typeset(node) {
    if (lazy && node.closest('[data-lazy-math]')) lazy.observe(node);
    else render(node);
  }
  function visit(node) {
    if (node.nodeType !== Node.ELEMENT_NODE) return;
    if (node.matches('[data-latex]')) typeset(node);
    node.querySelectorAll('[data-latex]').forEach(typeset);
  }
  const root = document.querySelector('main');
  if (!root) return;
  visit(root);
  new MutationObserver(records => {
    for (const record of records) record.addedNodes.forEach(visit);
  }).observe(root, { childList: true, subtree: true });
})();
