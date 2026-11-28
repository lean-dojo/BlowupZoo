(() => {
  const toggle = document.getElementById('hist-order');
  const nav = document.querySelector('.hist-periods');
  const content = document.querySelector('.hist-content');
  const links = [...nav.querySelectorAll('a')];
  const sections = links.map(a => document.getElementById(a.hash.slice(1)));
  let chronological = true;

  toggle.hidden = false;
  toggle.addEventListener('click', () => {
    chronological = !chronological;
    links.reverse();
    sections.reverse();
    nav.append(...links);
    content.append(...sections);
    for (const section of sections) {
      const events = section.querySelector('ol');
      events.append(...[...events.children].reverse());
    }
    toggle.textContent = chronological ? 'Sort by date · Oldest first' : 'Sort by date · Newest first';
    current();
  });
  function current() {
    let active = 0;
    for (let i = 1; i < sections.length; i++) {
      if (sections[i].getBoundingClientRect().top <= innerHeight * .27) active = i;
    }
    links.forEach((a, i) => {
      if (i === active) a.setAttribute('aria-current', 'location');
      else a.removeAttribute('aria-current');
    });
  }
  window.addEventListener('scroll', current, {passive: true});
  current();
})();
