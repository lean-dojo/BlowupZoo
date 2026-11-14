import { useLayoutEffect, useRef, useState } from 'react';
import { shortName, type SiteIndex } from './data';
import { chapterPath, navigate, nodePath } from './routes';
import { searchPassages } from './passages';

type Hit =
  | { kind: 'node'; id: string; title: string; detail: string; path: string }
  | { kind: 'chapter'; id: string; title: string; detail: string; path: string }
  | { kind: 'passage'; id: string; title: string; detail: string; path: string; match: [number, number] };

function score(haystack: string, query: string): number {
  const text = haystack.toLowerCase();
  if (text === query) return 0;
  if (text.startsWith(query)) return 1;
  const index = text.indexOf(query);
  if (index !== -1) return text[index - 1] === ' ' || text[index - 1] === '.' || text[index - 1] === '_' ? 2 : 3;
  // Several words match when each occurs, with underscores and dots read as spaces, so
  // "reduction integral" finds euler_reduction_integral_lower.
  const words = query.split(/[\s_.]+/).filter(Boolean);
  if (words.length < 2) return Infinity;
  const spaced = text.replace(/[_.]/g, ' ');
  return words.every(word => spaced.includes(word)) ? 4 : Infinity;
}

export default function Search({ index, close }: { index: SiteIndex; close: () => void }) {
  const [query, setQuery] = useState('');
  const [active, setActive] = useState(-1);
  const activeOption = useRef<HTMLButtonElement>(null);
  const normalized = query.trim().toLowerCase();
  const hits: Hit[] = [];
  if (normalized) {
    const scored: Array<{ hit: Hit; rank: number; order: number }> = [];
    index.data.chapters.forEach((chapter, order) => {
      const rank = Math.min(score(chapter.title, normalized), score(chapter.summary, normalized) + 2,
        ...chapter.toc.map(entry => score(entry.text, normalized) + 3));
      if (rank < Infinity) scored.push({ order, rank: rank - 0.5, hit: {
        kind: 'chapter', id: chapter.slug, title: chapter.title,
        detail: `Chapter ${Number(chapter.number)}`, path: chapterPath(chapter.slug),
      } });
    });
    index.data.nodes.forEach((node, order) => {
      const rank = Math.min(score(node.title, normalized), score(shortName(node.name), normalized),
        score(node.name, normalized) + 1);
      if (rank < Infinity) scored.push({ order, rank, hit: {
        kind: 'node', id: node.id, title: node.title,
        detail: `${node.kind} ${shortName(node.name)}`,
        path: nodePath(node.id),
      } });
    });
    scored.sort((left, right) => left.rank - right.rank || left.order - right.order);
    hits.push(...scored.slice(0, 25).map(entry => entry.hit));
    // Chapter text, including the text of closed details blocks; the chapter page opens the
    // block that holds the passage when it scrolls there.
    for (const passage of searchPassages(index.data.chapters, normalized)) {
      if (hits.length >= 40) break;
      hits.push({
        kind: 'passage', id: `${passage.slug}:${passage.order}`, title: passage.snippet,
        detail: `Chapter ${Number(passage.number)}${passage.section ? `, ${passage.section}` : ''}`,
        path: chapterPath(passage.slug, passage.anchor || undefined), match: [passage.matchStart, passage.matchEnd],
      });
    }
  }
  useLayoutEffect(() => { activeOption.current?.scrollIntoView({ block: 'nearest' }); }, [active]);
  const choose = (hit: Hit) => { close(); navigate(hit.path); };
  const move = (step: 1 | -1) => {
    if (!hits.length) return;
    setActive(current => current < 0 ? (step === 1 ? 0 : hits.length - 1) : (current + step + hits.length) % hits.length);
  };
  return <div className="search-backdrop" onMouseDown={event => event.target === event.currentTarget && close()}>
    <section className="search-dialog" role="dialog" aria-modal="true" aria-labelledby="search-label">
      <header className="dialog-heading">
        <label id="search-label" htmlFor="search">Search declarations and chapter text</label>
        <button type="button" className="dialog-close" onClick={close}>Close</button>
      </header>
      <input id="search" autoFocus type="search" role="combobox" aria-autocomplete="list"
        aria-expanded="true" aria-controls="search-results" placeholder="theoremH, vorticity, buoyancy"
        aria-activedescendant={active < 0 ? undefined : `search-hit-${active}`}
        value={query} onChange={event => { setQuery(event.target.value); setActive(-1); }}
        onKeyDown={event => {
          if (event.key === 'ArrowDown') { event.preventDefault(); move(1); }
          else if (event.key === 'ArrowUp') { event.preventDefault(); move(-1); }
          else if (event.key === 'Enter' && active >= 0) { event.preventDefault(); choose(hits[active]); }
          else if (event.key === 'Enter' && hits.length) { event.preventDefault(); choose(hits[0]); }
          else if (event.key === 'Escape') close();
        }} />
      <ol id="search-results" className="search-results" role="listbox">
        {hits.map((hit, position) => <li key={`${hit.kind}:${hit.id}`}>
          <button type="button" ref={active === position ? activeOption : null} id={`search-hit-${position}`}
            role="option" tabIndex={-1} aria-selected={active === position}
            onMouseEnter={() => setActive(position)} onClick={() => choose(hit)}>
            <small>{hit.detail}</small>
            {hit.kind === 'passage'
              ? <span className="search-snippet">{hit.title.slice(0, hit.match[0])}
                <mark>{hit.title.slice(hit.match[0], hit.match[1])}</mark>{hit.title.slice(hit.match[1])}</span>
              : <strong>{hit.title}</strong>}
          </button>
        </li>)}
        {normalized && !hits.length && <li className="search-empty">Nothing matches {JSON.stringify(query.trim())}.</li>}
      </ol>
    </section>
  </div>;
}
