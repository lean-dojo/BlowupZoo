(() => {
  'use strict';
  const zoo = document.getElementById('zoo-view'), map = document.getElementById('map-view');
  if (!zoo || !map) return;
  const zooLink = document.getElementById('zoo-view-link'), mapLink = document.getElementById('map-view-link');
  const frame = document.getElementById('zoo-map');
  let zooAnchor = '#zoo-results-map';

  function update() {
    const showMap = location.hash === '#map-view';
    if (!showMap) zooAnchor = location.hash.startsWith('#zoo-') ? location.hash : '#zoo-results-map';
    zoo.hidden = showMap;
    map.hidden = !showMap;
    (showMap ? zooLink : mapLink).removeAttribute('aria-current');
    (showMap ? mapLink : zooLink).setAttribute('aria-current', 'page');
    if (showMap && !frame.hasAttribute('src')) {
      const url = new URL(frame.dataset.src, location.href);
      url.searchParams.set('embed', '1');
      url.searchParams.set('theme', document.documentElement.dataset.theme);
      frame.src = url.href;
    }
    if (!showMap) window.dispatchEvent(new Event('resize'));
  }

  function switchTo(event, hash) {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    if (location.hash === hash) return;
    if (location.hash.startsWith('#zoo-')) zooAnchor = location.hash;
    location.hash = hash;
  }

  zooLink.addEventListener('click', (event) => switchTo(event, zooAnchor));
  mapLink.addEventListener('click', (event) => switchTo(event, '#map-view'));
  window.addEventListener('popstate', update);
  window.addEventListener('hashchange', update);
  update();
})();
