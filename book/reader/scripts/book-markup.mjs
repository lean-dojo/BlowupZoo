// The book's own Markdown extensions, shared by build-data.mjs and tested in book-markup.test.mjs.
//
//   ::: plain                  a plain-words box (a callout labelled "In plain words")
//   :::
//   ::: details Title          a collapsible block, closed by default, with Title as its toggle
//   :::
//   {{c04.q}}                  a glossary marker: the entry's label with a popover definition
//
// Containers do not nest, and only `plain` and `details` exist; tooling/check_chapters.py rejects
// anything else before the reader is built, and the rules here report the same problems through
// env.markupErrors so a direct run of the data step fails too. The content of a container is
// parsed by the normal block rules, so math, figures, Lean blocks and [[links]] inside a details
// block render exactly as they do outside it.

export const CONTAINER_KINDS = new Set(['plain', 'details']);
const CONTAINER_OPEN = /^:::[ \t]*([A-Za-z][\w-]*)(?:[ \t]+(.*?))?[ \t]*$/;
const CONTAINER_CLOSE = /^:::[ \t]*$/;
export const GLOSSARY_MARKER = /\{\{([^{}\n]*)\}\}/g;
export const GLOSSARY_KEY = /^c\d{2}\.[a-z0-9][a-z0-9_.-]*$/;

function markupError(env, message) {
  env.markupErrors = env.markupErrors ?? [];
  env.markupErrors.push(message);
}

function lineText(state, line) {
  return state.src.slice(state.bMarks[line] + state.tShift[line], state.eMarks[line]);
}

/** Block rule for `::: plain` and `::: details Title` (after markdown-it-container). */
export function containerRule(state, startLine, endLine, silent) {
  if (state.sCount[startLine] - state.blkIndent >= 4) return false;
  const opener = lineText(state, startLine).match(CONTAINER_OPEN);
  if (!opener) return false;
  const kind = opener[1];
  const title = (opener[2] ?? '').trim();
  if (silent) return true;
  const where = `${state.env.where ?? 'markdown'}:${startLine + 1 + (state.env.lineOffset ?? 0)}`;
  if (!CONTAINER_KINDS.has(kind)) markupError(state.env, `${where}: unknown container ::: ${kind}`);
  if (kind === 'details' && !title) markupError(state.env, `${where}: ::: details needs a title`);
  if (kind === 'plain' && title) markupError(state.env, `${where}: ::: plain takes no title`);
  if (state.env.containerDepth) markupError(state.env, `${where}: ::: ${kind} inside another container`);

  let nextLine = startLine;
  let closed = false;
  while (++nextLine < endLine) {
    const start = state.bMarks[nextLine] + state.tShift[nextLine];
    if (start < state.eMarks[nextLine] && state.sCount[nextLine] < state.blkIndent) break;
    if (state.sCount[nextLine] - state.blkIndent >= 4) continue;
    if (CONTAINER_CLOSE.test(lineText(state, nextLine))) { closed = true; break; }
  }
  if (!closed) markupError(state.env, `${where}: ::: ${kind} is never closed`);

  const oldParent = state.parentType;
  const oldLineMax = state.lineMax;
  state.parentType = 'container';
  state.lineMax = nextLine;
  const open = state.push('book_container_open', kind === 'details' ? 'details' : 'div', 1);
  open.block = true;
  open.info = kind;
  open.meta = { title };
  open.map = [startLine, nextLine];
  state.env.containerDepth = (state.env.containerDepth ?? 0) + 1;
  state.md.block.tokenize(state, startLine + 1, nextLine);
  state.env.containerDepth -= 1;
  const close = state.push('book_container_close', open.tag, -1);
  close.block = true;
  close.info = kind;
  state.parentType = oldParent;
  state.lineMax = oldLineMax;
  state.line = nextLine + (closed ? 1 : 0);
  return true;
}

/** Inline rule for `{{key}}`. Math and code spans are consumed by their own rules first. */
export function glossaryRule(state, silent) {
  const source = state.src;
  const start = state.pos;
  if (source.charCodeAt(start) !== 0x7b || source.charCodeAt(start + 1) !== 0x7b) return false;
  const end = source.indexOf('}}', start + 2);
  if (end === -1) return false;
  const key = source.slice(start + 2, end);
  if (!key.trim() || /[{}\n]/.test(key)) return false;
  if (!silent) {
    const token = state.push('glossary', 'span', 0);
    token.content = key.trim();
  }
  state.pos = end + 2;
  return true;
}

/** Plain text of an inline token's children, as a reader would read it (no TeX). */
export function inlineText(children, glossary) {
  let text = '';
  for (const child of children ?? []) {
    if (child.type === 'text' || child.type === 'code_inline') text += child.content;
    else if (child.type === 'softbreak' || child.type === 'hardbreak') text += ' ';
    else if (child.type === 'node_link') text += child.meta?.label ?? child.content.slice(child.content.lastIndexOf('.') + 1);
    else if (child.type === 'glossary') {
      const entry = glossary?.get(child.content);
      if (entry) text += stripMath(entry.label);
    } else if (child.type === 'image') text += child.content;
  }
  return text.replace(/\s+/g, ' ').trim();
}

function stripMath(text) {
  return text.replace(/\$+([^$]*)\$+/g, '$1');
}

/**
 * Core rule: give every details block an id (`details-<slug of its title>`, numbered when a title
 * repeats) and collect the chapter's searchable passages. A passage is the text of one block
 * (a paragraph, a list item, a table) with the anchor the reader should scroll to: the enclosing
 * details block, else the nearest heading. Runs after heading_ids, which sets heading ids.
 */
export function detailsAndPassagesRule(slugify, glossary) {
  return state => {
    if (state.inlineMode) return;
    const tokens = state.tokens;
    const seen = new Map();
    const passages = [];
    let anchor = '';
    let section = '';
    let outer = null;
    let table = null;
    for (let index = 0; index < tokens.length; index += 1) {
      const token = tokens[index];
      if (token.type === 'heading_open') {
        const text = inlineText(tokens[index + 1]?.children, glossary);
        anchor = token.attrGet('id') ?? anchor;
        section = text;
        index += 1;
        continue;
      }
      if (token.type === 'book_container_open' && token.info === 'details') {
        const stem = `details-${slugify(token.meta.title.replace(/\$[^$]*\$/g, m => m.slice(1, -1)))}`;
        const count = (seen.get(stem) ?? 0) + 1;
        seen.set(stem, count);
        const id = count === 1 ? stem : `${stem}-${count}`;
        token.attrSet('id', id);
        outer = { anchor, section };
        anchor = id;
        section = token.meta.title.replace(/\$([^$]*)\$/g, '$1');
        continue;
      }
      if (token.type === 'book_container_close' && token.info === 'details' && outer) {
        ({ anchor, section } = outer);
        outer = null;
        continue;
      }
      if (token.type === 'table_open') { table = []; continue; }
      if (token.type === 'table_close') {
        const text = table.join(' ').trim();
        if (text) passages.push({ anchor, section, text, hidden: Boolean(outer) });
        table = null;
        continue;
      }
      if (token.type !== 'inline') continue;
      const text = inlineText(token.children, glossary);
      if (!text) continue;
      if (table) table.push(text);
      else passages.push({ anchor, section, text, hidden: Boolean(outer) });
    }
    state.env.passages = passages;
  };
}

/** Merge glossary files ({file, entries}) into one Map; duplicate or malformed keys are errors. */
export function mergeGlossary(files) {
  const merged = new Map();
  const errors = [];
  for (const { file, entries } of files) {
    if (!entries || typeof entries !== 'object' || Array.isArray(entries)) {
      errors.push(`${file}: expected an object of glossary entries`);
      continue;
    }
    for (const [key, entry] of Object.entries(entries)) {
      if (key.startsWith('_')) continue;
      if (!GLOSSARY_KEY.test(key)) errors.push(`${file}: glossary key ${JSON.stringify(key)} is not cNN.key (lowercase ascii)`);
      if (!entry || typeof entry.label !== 'string' || !entry.label.trim()
        || typeof entry.text !== 'string' || !entry.text.trim()) {
        errors.push(`${file}: glossary entry ${key} needs a non-empty label and text`);
        continue;
      }
      if (merged.has(key)) {
        errors.push(`${file}: glossary key ${key} is also defined in ${merged.get(key).file}`);
        continue;
      }
      merged.set(key, { label: entry.label, text: entry.text, file });
    }
  }
  return { glossary: merged, errors };
}
