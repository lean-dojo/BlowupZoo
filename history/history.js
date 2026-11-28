(() => {
  const filter = document.querySelector('.hist-filter');
  const query = filter.querySelector('input');
  const sort = filter.querySelector('button');
  const output = filter.querySelector('output');
  const list = document.getElementById('hist-results');
  const more = document.getElementById('hist-more');
  const normalize = text => text.normalize('NFKD').replace(/[\u0300-\u036f]/g, '').toLowerCase();
  const papers = [...list.children].map(row => ({
    row,
    date: row.querySelector('time').dateTime,
    text: normalize([...row.querySelectorAll('time, a, small')].map(el => el.textContent).join(' '))
  }));
  const pageSize = 20;
  let newest = true;
  let shown = 0;
  let matches = [];

  function showMore() {
    const next = matches.slice(shown, shown + pageSize);
    list.append(...next.map(paper => paper.row));
    shown += next.length;
    more.hidden = shown >= matches.length;
    output.textContent = matches.length ? 'Showing ' + shown + ' of ' + matches.length.toLocaleString()
      + (matches.length === 1 ? ' paper' : ' papers') : 'No matching papers';
  }

  function refresh() {
    const terms = normalize(query.value.trim()).split(/\s+/).filter(Boolean);
    matches = papers.filter(paper => terms.every(term => paper.text.includes(term)));
    if (!newest) matches.sort((a, b) => a.date.localeCompare(b.date));
    shown = 0;
    list.replaceChildren();
    showMore();
  }

  sort.addEventListener('click', () => {
    newest = !newest;
    sort.textContent = newest ? 'Date ↓ Newest first' : 'Date ↑ Oldest first';
    refresh();
  });
  more.addEventListener('click', showMore);
  query.addEventListener('input', refresh);
  filter.hidden = false;
  refresh();
})();
