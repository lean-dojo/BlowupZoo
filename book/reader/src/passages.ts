// Full-text search over chapter passages (see Passage in types.ts). Kept free of React and of
// the other modules so scripts/passages.test.mjs can run it directly.

export type PassageSource = {
  slug: string;
  number: string;
  passages: Array<{ anchor: string; section: string; text: string; hidden: boolean }>;
};

export type PassageHit = {
  slug: string;
  number: string;
  anchor: string;
  section: string;
  hidden: boolean;
  snippet: string;
  // Position of the match inside `snippet`, for highlighting.
  matchStart: number;
  matchEnd: number;
  order: number;
};

const SNIPPET_RADIUS = 70;

/**
 * Passages containing `query` (case-insensitive; several words match when all occur, the snippet
 * then centres on the first word). At most `perChapter` hits per chapter, in reading order.
 */
export function searchPassages(chapters: PassageSource[], query: string, perChapter = 4): PassageHit[] {
  const normalized = query.trim().toLowerCase().replace(/\s+/g, ' ');
  if (normalized.length < 3) return [];
  const words = normalized.split(' ');
  const hits: PassageHit[] = [];
  let order = 0;
  for (const chapter of chapters) {
    let count = 0;
    for (const passage of chapter.passages ?? []) {
      order += 1;
      const lower = passage.text.toLowerCase();
      let at = lower.indexOf(normalized);
      let length = normalized.length;
      if (at === -1) {
        if (words.length < 2 || !words.every(word => lower.includes(word))) continue;
        at = lower.indexOf(words[0]);
        length = words[0].length;
      }
      const from = Math.max(0, at - SNIPPET_RADIUS);
      const to = Math.min(passage.text.length, at + length + SNIPPET_RADIUS);
      const head = from > 0 ? '…' : '';
      const slice = passage.text.slice(from, to);
      const lead = slice.length - slice.trimStart().length;
      const snippet = `${head}${slice.trim()}${to < passage.text.length ? '…' : ''}`;
      const matchStart = head.length + (at - from) - lead;
      hits.push({
        slug: chapter.slug, number: chapter.number, anchor: passage.anchor, section: passage.section,
        hidden: passage.hidden, snippet, matchStart, matchEnd: matchStart + length, order,
      });
      if (++count >= perChapter) break;
    }
  }
  return hits;
}
