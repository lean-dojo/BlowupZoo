#!/usr/bin/env node
// Build-time data step for the book reader.
//
// Reads the exported node data (data/nodes.json) and the Markdown content (content/),
// renders Markdown and math to HTML,
// highlights Lean, resolves [[Full.Lean.Name]] links, and writes:
//   public/data/site.json           everything the app needs, fetched once at startup
//   public/mathjax.css, public/mathjax/fonts/woff-v2/   offline MathJax output
//
// The book root defaults to the parent of this reader directory. build.sh sets BOOK_ROOT because
// it builds from a copy of reader/ in a separate build directory. BOOK_REPO is the Lean checkout
// whose import graph the dependency page draws.

import { createRequire } from 'node:module';
import { cp, mkdir, readdir, readFile, writeFile } from 'node:fs/promises';
import { existsSync } from 'node:fs';
import path from 'node:path';
import process from 'node:process';
import MarkdownIt from 'markdown-it';
import { highlightLeanLines, isCommentLine } from './lean-highlight.mjs';
import { buildModuleGraph } from './module-graph.mjs';
import { containerRule, detailsAndPassagesRule, glossaryRule, mergeGlossary } from './book-markup.mjs';

const require = createRequire(import.meta.url);
const readerDir = path.resolve(import.meta.dirname, '..');
const siteRoot = process.env.BOOK_ROOT
  ? path.resolve(process.env.BOOK_ROOT) : path.resolve(readerDir, '..');
const repoRoot = path.resolve(process.env.BOOK_REPO ?? path.join(path.dirname(new URL(import.meta.url).pathname), '..', '..', '..'));

// Parts of the book, by chapter number, from content/parts.json: the opening, the Alpöge–Buckmaster
// proofs, the OpenAI proofs, and the closing chapter on reading the Lean source.
const PARTS = JSON.parse(await readFile(path.join(siteRoot, 'content', 'parts.json'), 'utf8')).parts
  .map(({ id, label, first, last }) => ({ id, label, first: Number(first), last: Number(last) }));
function partOf(number) {
  const n = Number(number);
  return PARTS.find(part => n >= part.first && n <= part.last) ?? PARTS[PARTS.length - 1];
}
const publicDir = path.join(readerDir, 'public');
const warnings = [];
const unresolvedLinks = [];
const warn = message => { warnings.push(message); console.warn(`warning: ${message}`); };
// Problems that fail the build (see checkInternalLinks and the report at the end of main).
const errors = [];
const pending = [];
const fail = message => { errors.push(message); console.error(`error: ${message}`); };

function describePath(file) {
  const relative = path.relative(siteRoot, file);
  return relative.startsWith('..') ? file : relative;
}

function escapeHtml(value) {
  return value.replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;');
}

// Keep short names together, but leave room for list indentation on narrow phones.
// Longer identifiers can wrap at the joints supplied by jointsHtml.
const JOINT_MIN_LENGTH = 28;

/**
 * Escaped HTML for a code span, with a <wbr> after every joint inside a token longer than
 * JOINT_MIN_LENGTH. A path (a token with a slash) breaks only at its slashes, so `Runtime.lean`
 * stays whole at the end of a path; a name breaks at dots, underscores and hyphens. The joint
 * must follow an identifier character (so the leading dashes of `--skip-lean` are not joints)
 * and precede a letter (so `2026-09-07` and `3.75` stay whole). Tokens are split on whitespace
 * after escaping; the entities escapeHtml produces contain no joint characters.
 */
function jointsHtml(text) {
  return escapeHtml(text).split(/(\s+)/).map(part => {
    if (part.length <= JOINT_MIN_LENGTH) return part;
    const joints = part.includes('/') ? /(?<=[\p{L}\p{N}?!'])(\/+)(?=\p{L})/gu : /(?<=[\p{L}\p{N}?!'])([._-]+)(?=\p{L})/gu;
    return part.replace(joints, '$1<wbr>');
  }).join('');
}

/** An inline code span: joints in long tokens, `is-short` on a span that should move whole. */
function codeHtml(text, extraClass = '') {
  const classes = [extraClass, text.length <= JOINT_MIN_LENGTH ? 'is-short' : ''].filter(Boolean);
  const attribute = classes.length ? ` class="${classes.join(' ')}"` : '';
  return `<code${attribute}>${jointsHtml(text)}</code>`;
}

async function readText(file) {
  return readFile(file, 'utf8');
}

async function listMarkdown(dir) {
  if (!existsSync(dir)) return [];
  const entries = await readdir(dir);
  return entries.filter(name => name.endsWith('.md')).sort()
    .map(name => path.join(dir, name));
}

// ---------------------------------------------------------------------------------------------
// Required inputs.

async function loadNodes() {
  const file = path.join(siteRoot, 'data', 'nodes.json');
  if (!existsSync(file)) throw new Error(`${file}: missing declaration data; run tooling/export.sh`);
  const data = JSON.parse(await readText(file));
  if (!Array.isArray(data.nodes) || !Array.isArray(data.phases)) {
    throw new Error(`${file}: expected {source, phases, nodes}`);
  }
  return { data, file };
}

/**
 * Every content/glossary/*.json merged into one Map from key to {label, text, file}. A key defined
 * twice, or an entry without a label or text, fails the build.
 */
async function loadGlossary() {
  const directory = path.join(siteRoot, 'content', 'glossary');
  if (!existsSync(directory)) return new Map();
  const files = [];
  for (const name of (await readdir(directory)).filter(name => name.endsWith('.json')).sort()) {
    const file = path.join(directory, name);
    try {
      files.push({ file: describePath(file), entries: JSON.parse(await readText(file)) });
    } catch (error) {
      fail(`${describePath(file)}: not valid JSON (${error.message})`);
    }
  }
  const { glossary, errors: problems } = mergeGlossary(files);
  for (const message of problems) fail(message);
  return glossary;
}

async function chapterFiles() {
  const directory = path.join(siteRoot, 'content', 'chapters');
  const files = await listMarkdown(directory);
  if (!files.length) throw new Error(`${directory}: no Markdown chapters found`);
  return files;
}

// ---------------------------------------------------------------------------------------------
// MathJax, run once at build time so the site ships no MathJax JavaScript.

const MathJax = await require('mathjax').init({
  loader: { load: ['input/tex', 'output/chtml'] },
  tex: { packages: { '[+]': ['ams'] } },
  chtml: { adaptiveCSS: false, fontURL: './mathjax/fonts/woff-v2' },
});
const adaptor = MathJax.startup.adaptor;

function typesetMath(tex, display, where) {
  const node = MathJax.tex2chtml(tex, { display });
  const html = adaptor.outerHTML(node);
  if (html.includes('mjx-merror')) fail(`${where}: MathJax could not parse ${JSON.stringify(tex)}`);
  return html;
}

// ---------------------------------------------------------------------------------------------
// Node index and identifier resolution.

let nodeIndex = { byId: new Map(), byShort: new Map() };

function shortName(fullName) {
  return fullName.slice(fullName.lastIndexOf('.') + 1);
}

function buildNodeIndex(nodes) {
  const byId = new Map();
  const byShort = new Map();
  for (const node of nodes) {
    byId.set(node.id, node);
    const short = shortName(node.name);
    if (!byShort.has(short)) byShort.set(short, []);
    byShort.get(short).push(node);
  }
  nodeIndex = { byId, byShort };
}

/** Resolve a written name to a node id: exact id, then a unique suffix on a dot boundary. */
function resolveNodeName(written) {
  if (nodeIndex.byId.has(written)) return written;
  const candidates = nodeIndex.byShort.get(shortName(written)) ?? [];
  const suffixMatches = candidates.filter(node => node.name === written
    || node.name.endsWith(`.${written}`));
  return suffixMatches.length === 1 ? suffixMatches[0].id : null;
}

/** Resolver for identifiers inside Lean code: only unambiguous matches become links. */
function identifierResolver(selfId) {
  return name => {
    const target = resolveNodeName(name);
    return target && target !== selfId ? target : null;
  };
}

// ---------------------------------------------------------------------------------------------
// Markdown: markdown-it plus rules for math, node links, citations, figures, heading ids.

function mathInlineRule(state, silent) {
  const source = state.src;
  const start = state.pos;
  if (source.charCodeAt(start) !== 0x24 /* $ */) return false;
  const display = source.charCodeAt(start + 1) === 0x24;
  const marker = display ? '$$' : '$';
  const contentStart = start + marker.length;
  if (!display) {
    // Inline math must not start with whitespace, end with whitespace, or span lines, and a
    // closing dollar directly followed by a digit is a price, not math.
    if (/\s/.test(source[contentStart] ?? ' ')) return false;
  }
  let end = source.indexOf(marker, contentStart);
  while (end !== -1) {
    if (display) break;
    const before = source[end - 1];
    const after = source[end + 1];
    if (!/\s/.test(before) && !/[0-9]/.test(after ?? '') && !source.slice(contentStart, end).includes('\n')) break;
    if (source.slice(contentStart, end).includes('\n')) return false;
    end = source.indexOf(marker, end + 1);
  }
  if (end === -1 || end === contentStart) return false;
  if (!silent) {
    const token = state.push(display ? 'math_display_inline' : 'math_inline', 'math', 0);
    token.content = source.slice(contentStart, end);
  }
  state.pos = end + marker.length;
  return true;
}

function mathBlockRule(state, startLine, endLine, silent) {
  let pos = state.bMarks[startLine] + state.tShift[startLine];
  const max = state.eMarks[startLine];
  if (state.sCount[startLine] - state.blkIndent >= 4) return false;
  if (state.src.slice(pos, pos + 2) !== '$$') return false;
  const firstLine = state.src.slice(pos + 2, max);
  if (silent) return true;
  let content;
  let nextLine = startLine;
  if (firstLine.trim().endsWith('$$') && firstLine.trim().length > 2) {
    content = firstLine.trim().slice(0, -2);
    nextLine = startLine + 1;
  } else {
    const lines = [firstLine];
    nextLine = startLine + 1;
    let closed = false;
    while (nextLine < endLine) {
      pos = state.bMarks[nextLine] + state.tShift[nextLine];
      const lineText = state.src.slice(pos, state.eMarks[nextLine]);
      if (lineText.trim().endsWith('$$')) {
        lines.push(lineText.trim().slice(0, -2));
        closed = true;
        nextLine += 1;
        break;
      }
      lines.push(lineText);
      nextLine += 1;
    }
    if (!closed) return false;
    content = lines.join('\n');
  }
  state.line = nextLine;
  const token = state.push('math_block', 'math', 0);
  token.block = true;
  token.content = content.trim();
  token.map = [startLine, nextLine];
  return true;
}

function nodeLinkRule(state, silent) {
  const source = state.src;
  const start = state.pos;
  if (source.slice(start, start + 2) !== '[[') return false;
  const end = source.indexOf(']]', start + 2);
  if (end === -1) return false;
  const inner = source.slice(start + 2, end);
  if (inner.includes('\n') || !inner.trim()) return false;
  if (!silent) {
    const [written, label] = inner.split('|').map(part => part.trim());
    const token = state.push('node_link', 'a', 0);
    token.content = written;
    token.meta = { label: label || null };
  }
  state.pos = end + 2;
  return true;
}

function citationRule(state, silent) {
  const source = state.src;
  const start = state.pos;
  if (source.slice(start, start + 2) !== '[@') return false;
  const end = source.indexOf(']', start + 2);
  if (end === -1) return false;
  const key = source.slice(start + 2, end).trim();
  if (!/^[A-Za-z0-9_:.-]+$/.test(key)) return false;
  if (!silent) {
    const token = state.push('citation', 'a', 0);
    token.content = key;
  }
  state.pos = end + 1;
  return true;
}

function slugify(text) {
  return text.toLowerCase().normalize('NFKD').replace(/[^\w\s-]/g, '').trim()
    .replace(/[\s_]+/g, '-').replace(/-+/g, '-') || 'section';
}

function headingIdsRule(state) {
  const tokens = state.tokens;
  const seen = new Map();
  const toc = [];
  for (let index = 0; index < tokens.length; index += 1) {
    const token = tokens[index];
    if (token.type !== 'heading_open') continue;
    const inline = tokens[index + 1];
    const text = inline.children
      .filter(child => child.type === 'text' || child.type === 'code_inline')
      .map(child => child.content).join('');
    let id = slugify(text);
    const count = seen.get(id) ?? 0;
    seen.set(id, count + 1);
    if (count) id = `${id}-${count + 1}`;
    token.attrSet('id', id);
    toc.push({ level: Number(token.tag.slice(1)), id, text });
  }
  state.env.toc = toc;
}

function figureRule(state) {
  const tokens = state.tokens;
  const seen = new Map();
  state.env.figures = state.env.figures ?? [];
  for (let index = 0; index + 2 < tokens.length; index += 1) {
    const [open, inline, close] = [tokens[index], tokens[index + 1], tokens[index + 2]];
    if (open.type !== 'paragraph_open' || inline.type !== 'inline' || close.type !== 'paragraph_close') continue;
    const children = inline.children.filter(child => !(child.type === 'text' && !child.content.trim()));
    if (children.length !== 1 || children[0].type !== 'image') continue;
    const image = children[0];
    const src = image.attrGet('src') ?? '';
    const alt = image.content;
    const caption = image.attrGet('title') ?? alt;
    const stem = `figure-${slugify(path.basename(src, path.extname(src)))}`;
    const count = (seen.get(stem) ?? 0) + 1;
    seen.set(stem, count);
    const id = count === 1 ? stem : `${stem}-${count}`;
    const ordinal = state.env.figures.length + 1;
    const number = state.env.chapterNumber
      ? `${Number(state.env.chapterNumber)}.${ordinal}` : String(ordinal);
    const figure = new state.Token('html_block', '', 0);
    figure.block = true;
    // The image links to its own file so a plot downscaled to the measure can be opened at full
    // size; the caption repeats the link in words for readers who do not try clicking an image.
    const fullSize = `href="${escapeHtml(src)}" target="_blank" rel="noreferrer"`;
    figure.content = `<figure class="figure" id="${escapeHtml(id)}"><a ${fullSize} title="Open the full-size image">`
      + `<img src="${escapeHtml(src)}" alt="${escapeHtml(alt)}" loading="lazy"></a>`
      + `<figcaption><strong class="figure-number">Figure ${number}.</strong> `
      + `${caption ? escapeHtml(caption) : ''}<a class="figure-full" ${fullSize}>Full size</a></figcaption>`
      + '</figure>\n';
    state.env.figures.push(src);
    tokens.splice(index, 3, figure);
  }
}

function dropLeadingTitle(state) {
  const tokens = state.tokens;
  if (tokens[0]?.type === 'heading_open' && tokens[0].tag === 'h1') tokens.splice(0, 3);
}

function createMarkdown(references, glossary) {
  const md = new MarkdownIt({ html: true, linkify: false, typographer: false });
  md.inline.ruler.before('escape', 'math_inline', mathInlineRule);
  md.inline.ruler.before('link', 'glossary', glossaryRule);
  md.inline.ruler.before('link', 'node_link', nodeLinkRule);
  md.inline.ruler.before('link', 'citation', citationRule);
  md.block.ruler.before('fence', 'math_block', mathBlockRule, { alt: ['paragraph', 'reference', 'blockquote', 'list'] });
  md.block.ruler.before('fence', 'book_container', containerRule, { alt: ['paragraph', 'reference', 'blockquote', 'list'] });
  md.core.ruler.push('drop_leading_title', dropLeadingTitle);
  md.core.ruler.push('heading_ids', headingIdsRule);
  md.core.ruler.push('details_and_passages', detailsAndPassagesRule(slugify, glossary));
  md.core.ruler.push('figures', figureRule);

  // `::: plain` is a labelled note; `::: details Title` is a native <details>, closed by default
  // (the reader opens them all in Full reading mode, and opens the one holding a link target).
  // The details body has no side padding, so wide tables, figures and Lean blocks inside it are
  // laid out against the same column as outside.
  // A title is rendered with an env of its own: renderInline runs the core rules, which would
  // otherwise replace the page's toc and passages. Links in it still count for the page. A
  // glossary button inside <summary> would toggle the block, so a title shows markers literally
  // (check_chapters.py rejects them there).
  const renderSummary = (title, env) => {
    env.mentions = env.mentions ?? new Set();
    env.unresolved = env.unresolved ?? [];
    return md.renderInline(title, { where: env.where, mentions: env.mentions, unresolved: env.unresolved, glossary: false });
  };
  md.renderer.rules.book_container_open = (tokens, index, options, env) => {
    const token = tokens[index];
    if (token.info === 'details') {
      const id = token.attrGet('id');
      return `<details class="details-block"${id ? ` id="${escapeHtml(id)}"` : ''}><summary>`
        + `<span class="details-title">${renderSummary(token.meta.title, env)}</span>`
        + '</summary><div class="details-body">\n';
    }
    return '<div class="plain-box" role="note"><p class="plain-box-label">In plain words</p>\n';
  };
  md.renderer.rules.book_container_close = (tokens, index) =>
    (tokens[index].info === 'details' ? '</div></details>\n' : '</div>\n');

  // A glossary marker renders the entry's label as a button; the definition follows in a hidden
  // span the button is described by, which the reader shows in a popover on hover, focus or tap
  // (src/glossary.ts). Only chapters and the landing page have glossary markers (env.glossary).
  md.renderer.rules.glossary = (tokens, index, options, env) => {
    const key = tokens[index].content;
    const entry = glossary.get(key);
    if (!env.glossary) return escapeHtml(`{{${key}}}`);
    if (!entry) {
      fail(`${env.where}: glossary marker {{${key}}} has no entry in content/glossary`);
      return escapeHtml(`{{${key}}}`);
    }
    env.glossaryUsed = env.glossaryUsed ?? new Set();
    env.glossaryUsed.add(key);
    env.glossaryCount = (env.glossaryCount ?? 0) + 1;
    const id = `gloss-${env.glossaryCount}`;
    const inner = { where: `${entry.file} ${key}` };
    return `<span class="gloss"><button type="button" class="gloss-term" data-gloss="${escapeHtml(key)}" aria-describedby="${id}">`
      + `${md.renderInline(entry.label, inner)}</button>`
      + `<span class="gloss-text" id="${id}" hidden>${md.renderInline(entry.text, inner)}</span></span>`;
  };

  // Tables scroll inside a wrapper when their columns do not fit the measure; the reader marks
  // the wrapper while there is more to the right (see markOverflow in App.tsx).
  md.renderer.rules.table_open = () => '<div class="table-scroll"><table>\n';
  md.renderer.rules.table_close = () => '</table></div>\n';

  // A long token in inline code gets a break opportunity after each joint (a slash, dot,
  // underscore or hyphen that follows a word character and precedes a letter), the rule the Lean
  // highlighter uses for identifiers. A path such as `Formats/BinaryInterchange/Format/
  // Definition.lean` then wraps at a slash, in prose and in a table cell, instead of at an
  // arbitrary letter (styles.css keeps break-word only as the fallback for a jointless token).
  // A short span (at most JOINT_MIN_LENGTH characters) fits a line by itself at every width the
  // reader serves, so it gets no joints and is marked `is-short`, which styles.css keeps on one
  // line: without that the browser's own rule breaks `pass5-final2` after the hyphen at a line
  // end, where moving it whole reads better. <wbr> has no text content, so copied text is
  // unchanged.
  md.renderer.rules.code_inline = (tokens, index) => codeHtml(tokens[index].content);

  md.renderer.rules.math_inline = (tokens, index, options, env) =>
    typesetMath(tokens[index].content, false, env.where);
  md.renderer.rules.math_display_inline = (tokens, index, options, env) =>
    `<span class="math-display-inline">${typesetMath(tokens[index].content, true, env.where)}</span>`;
  md.renderer.rules.math_block = (tokens, index, options, env) =>
    `<div class="math-display">${typesetMath(tokens[index].content, true, env.where)}</div>\n`;

  md.renderer.rules.node_link = (tokens, index, options, env) => {
    const written = tokens[index].content;
    const label = tokens[index].meta?.label;
    const target = resolveNodeName(written);
    if (target) {
      env.mentions = env.mentions ?? new Set();
      env.mentions.add(target);
      return `<a class="node-link" href="#/node/${encodeURIComponent(target)}" title="${escapeHtml(target)}">`
        + `${codeHtml(label ?? shortName(written))}</a>`;
    }
    env.unresolved = env.unresolved ?? [];
    env.unresolved.push(written);
    // Show the short name, as a resolved link would, so a miss reads the way the author wrote the
    // sentence; the full name stays in the title attribute for anyone who wants to look it up.
    const title = `${escapeHtml(written)} (not among the exported declarations)`;
    return codeHtml(label ?? shortName(written), 'node-link-missing').replace('<code', `<code title="${title}"`);
  };

  md.renderer.rules.citation = (tokens, index) => {
    const key = tokens[index].content;
    const position = references.findIndex(reference => reference.key === key);
    if (position === -1) return `[@${escapeHtml(key)}]`;
    return `<a class="citation" href="#/references/${encodeURIComponent(key)}">[${position + 1}]</a>`;
  };

  md.renderer.rules.fence = (tokens, index, options, env) => {
    const token = tokens[index];
    const language = (token.info || '').trim().split(/\s+/)[0];
    const code = token.content.replace(/\n$/, '');
    if (language === 'lean') {
      // Same markup as the LeanBlock component: one block-level span per line (so a copied
      // selection keeps its line breaks) and `is-comment` on comment-only lines, which the
      // stylesheet wraps so a `-- result` stays visible when the code is wider than the column.
      // The info string may carry `standalone` or `nocheck` for the chapter checker; both are
      // rendered the same way here.
      const lines = highlightLeanLines(code, identifierResolver(null));
      const body = lines.map(line => `<span class="lean-line${isCommentLine(line) ? ' is-comment' : ''}">`
        + `<span class="lean-line-code">${line}</span></span>`).join('');
      return `<div class="lean-block"><div class="lean-block-bar"><span>Lean</span></div>`
        + `<pre><code class="lean">${body}</code></pre></div>\n`;
    }
    const attribute = language ? ` data-language="${escapeHtml(language)}"` : '';
    return `<pre class="code-block"${attribute}><code>${escapeHtml(code)}</code></pre>\n`;
  };
  return md;
}

function renderMarkdown(md, text, where, chapterNumber, { glossary = false, lineOffset = 0 } = {}) {
  const env = { where, chapterNumber, glossary, lineOffset };
  const html = md.render(text, env);
  for (const message of env.markupErrors ?? []) fail(message);
  return {
    html,
    passages: env.passages ?? [],
    glossaryUsed: [...(env.glossaryUsed ?? [])],
    toc: env.toc ?? [],
    mentions: [...(env.mentions ?? [])],
    unresolved: env.unresolved ?? [],
    figures: env.figures ?? [],
  };
}

// ---------------------------------------------------------------------------------------------
// Chapter front matter: a small YAML subset (scalars, [a, b] lists, and "- item" lists).

function parseFrontMatter(text, file) {
  const match = text.match(/^---\r?\n([\s\S]*?)\r?\n---\r?\n?/);
  if (!match) return { meta: {}, body: text };
  const meta = {};
  let currentList = null;
  for (const rawLine of match[1].split(/\r?\n/)) {
    const line = rawLine.replace(/\s+$/, '');
    if (!line.trim() || line.trim().startsWith('#')) continue;
    const item = line.match(/^\s+-\s*(.+)$/);
    if (item && currentList) { currentList.push(unquote(item[1])); continue; }
    const pair = line.match(/^([A-Za-z_][\w-]*):\s*(.*)$/);
    if (!pair) { warn(`${file}: cannot parse front matter line ${JSON.stringify(line)}`); continue; }
    const [, key, rawValue] = pair;
    if (rawValue === '') { currentList = []; meta[key] = currentList; continue; }
    currentList = null;
    if (rawValue.startsWith('[') && rawValue.endsWith(']')) {
      meta[key] = rawValue.slice(1, -1).split(',').map(part => unquote(part.trim())).filter(Boolean);
    } else meta[key] = unquote(rawValue);
  }
  return { meta, body: text.slice(match[0].length) };
}

function unquote(value) {
  const trimmed = value.trim();
  if ((trimmed.startsWith('"') && trimmed.endsWith('"')) || (trimmed.startsWith("'") && trimmed.endsWith("'"))) {
    return trimmed.slice(1, -1);
  }
  return trimmed;
}

// ---------------------------------------------------------------------------------------------
// Main.

/**
 * Every `#/chapter/<slug>` and `#/chapter/<slug>/<anchor>` link in the chapters and the landing
 * page must name a chapter, and the anchor must be a heading or figure id of that chapter. A link
 * to a chapter of the plan (a phase's `chapter` in phases.json) whose file does not exist yet is
 * recorded as pending, not as an error, so the book builds while chapters are being written.
 */
function checkInternalLinks(chapters, landing, dataPhases) {
  const idsOf = html => new Set([...html.matchAll(/\sid="([^"]+)"/g)].map(match => match[1]));
  const bySlug = new Map(chapters.map(chapter => [chapter.slug, idsOf(chapter.html)]));
  const planned = new Set(dataPhases.map(phase => phase.chapter).filter(Boolean));
  const pages = [...chapters.map(chapter => [chapter.file, chapter.html]), ['content/landing.md', landing.html]];
  for (const [where, html] of pages) {
    for (const match of html.matchAll(/href="#\/chapter\/([^"/#]+)(?:\/([^"]+))?"/g)) {
      const [, slug, anchor] = match;
      const target = `#/chapter/${slug}${anchor ? `/${anchor}` : ''}`;
      if (!bySlug.has(slug)) {
        if (planned.has(slug)) pending.push(`${where}: ${target} (chapter not written yet)`);
        else fail(`${where}: link ${target} names no chapter`);
      } else if (anchor && !bySlug.get(slug).has(decodeURIComponent(anchor))) {
        fail(`${where}: link ${target} names no heading or figure of that chapter`);
      }
    }
  }
}

async function main() {
  const { data, file: nodesFile } = await loadNodes();
  buildNodeIndex(data.nodes);
  const phases = data.phases.map(({ id, title, part }) => ({ id, title, part: part ?? '' }));
  const phaseIds = new Set(phases.map(phase => phase.id));
  // Chapter front matter may name a phase by its id or by the chapter slug it belongs to.
  const phaseByChapter = new Map(data.phases.filter(phase => phase.chapter).map(phase => [phase.chapter, phase.id]));

  const parsed = JSON.parse(await readText(path.join(siteRoot, 'content', 'references.json')));
  const references = (Array.isArray(parsed) ? parsed : parsed.references ?? []).map(reference => ({
    key: String(reference.key),
    authors: reference.authors ?? '',
    title: reference.title ?? '',
    venue: reference.venue ?? '',
    year: reference.year === undefined ? '' : String(reference.year),
    url: reference.url ?? '',
  }));

  const glossary = await loadGlossary();
  const md = createMarkdown(references, glossary);
  const glossaryUsed = new Set();

  // Chapters.
  const files = await chapterFiles();
  const assetsDir = path.join(siteRoot, 'content', 'assets');
  const chapters = [];
  for (const file of files) {
    const text = await readText(file);
    const { meta, body } = parseFrontMatter(text, file);
    const base = path.basename(file, '.md');
    const numberFromName = base.match(/^(\d{2})-/);
    const slug = meta.slug ?? base.replace(/^\d{2}-/, '');
    const number = String(meta.number ?? numberFromName?.[1] ?? '').padStart(2, '0');
    const lineOffset = text.slice(0, text.length - body.length).split('\n').length - 1;
    const rendered = renderMarkdown(md, body, path.relative(siteRoot, file), number, { glossary: true, lineOffset });
    rendered.glossaryUsed.forEach(key => glossaryUsed.add(key));
    const chapterPhases = Array.isArray(meta.phases) ? meta.phases : meta.phases ? [meta.phases] : [];
    for (const id of chapterPhases) {
      if (!phaseIds.has(id) && !phaseByChapter.has(id)) warn(`${path.relative(siteRoot, file)}: unknown phase ${id} in front matter`);
    }
    if (rendered.unresolved.length) {
      unresolvedLinks.push({ file: path.relative(siteRoot, file), names: rendered.unresolved });
      console.warn(`warning: ${path.relative(siteRoot, file)}: ${rendered.unresolved.length} [[node link]]`
        + `${rendered.unresolved.length === 1 ? '' : 's'} not among the exported declarations`);
    }
    for (const figure of rendered.figures) {
      const relative = figure.replace(/^assets\//, '');
      if (!figure.startsWith('assets/') || !existsSync(path.join(assetsDir, relative))) {
        fail(`${path.relative(siteRoot, file)}: figure ${figure} not found under content/assets`);
      }
    }
    chapters.push({
      number,
      part: (({ id, label }) => ({ id, label }))(partOf(number)),
      slug,
      title: meta.title ?? slug,
      summary: meta.summary ?? '',
      file: path.relative(siteRoot, file),
      html: rendered.html,
      toc: rendered.toc.filter(entry => entry.level >= 2 && entry.level <= 3),
      passages: rendered.passages,
      mentions: rendered.mentions,
    });
  }
  chapters.sort((left, right) => left.number.localeCompare(right.number) || left.slug.localeCompare(right.slug));
  const slugs = new Set();
  for (const chapter of chapters) {
    if (slugs.has(chapter.slug)) fail(`duplicate chapter slug ${chapter.slug}`);
    slugs.add(chapter.slug);
  }

  // Landing.
  // The overview's header comes from landing.md's front matter: `lede` (one paragraph under the
  // title) and `authors` (a list of "Name (Affiliation)" strings). Both are optional.
  const { meta, body } = parseFrontMatter(
    await readText(path.join(siteRoot, 'content', 'landing.md')), 'landing.md');
  for (const key of Object.keys(meta)) {
    if (!['lede', 'authors'].includes(key)) warn(`landing.md: unknown front matter key ${key}`);
  }
  const landing = {
    lede: typeof meta.lede === 'string' ? meta.lede : undefined,
    authors: Array.isArray(meta.authors) ? meta.authors : undefined,
    html: renderMarkdown(md, body, 'landing.md', undefined, { glossary: true }).html,
  };
  for (const [key, entry] of glossary) {
    if (!glossaryUsed.has(key)) warn(`${entry.file}: glossary entry ${key} is not used by any chapter`);
  }

  checkInternalLinks(chapters, landing, data.phases);

  // Nodes: highlighted statement and source, rendered docstring, dependents, mentions.
  const dependents = new Map();
  for (const node of data.nodes) {
    for (const dependency of node.dependencies ?? []) {
      if (!nodeIndex.byId.has(dependency)) {
        warn(`${node.id}: dependency ${dependency} is not an exported node`);
        continue;
      }
      if (!dependents.has(dependency)) dependents.set(dependency, []);
      dependents.get(dependency).push(node.id);
    }
    if (!phaseIds.has(node.phase)) warn(`${node.id}: unknown phase ${node.phase}`);
  }
  const mentionedBy = new Map();
  for (const chapter of chapters) {
    for (const id of chapter.mentions) {
      if (!mentionedBy.has(id)) mentionedBy.set(id, []);
      mentionedBy.get(id).push(chapter.slug);
    }
  }
  const nodes = data.nodes.map(node => {
    const resolve = identifierResolver(node.id);
    const docstring = node.docstring ?? '';
    return {
      ...node,
      dependencies: (node.dependencies ?? []).filter(id => nodeIndex.byId.has(id)),
      dependents: dependents.get(node.id) ?? [],
      chapters: mentionedBy.get(node.id) ?? [],
      statementLines: highlightLeanLines(node.statement ?? '', resolve),
      sourceLines: highlightLeanLines(node.leanSource ?? '', resolve),
      docstringHtml: docstring ? renderMarkdown(md, docstring, `${node.id} docstring`).html : '',
    };
  });

  const site = {
    generatedAt: new Date().toISOString(),
    source: data.source,
    origin: {
      nodes: describePath(nodesFile),
      chapters: 'content/chapters',
    },
    phases,
    parts: PARTS.map(({ id, label }) => ({ id, label })),
    nodes,
    modules: existsSync(repoRoot) ? await buildModuleGraph(repoRoot) : [],
    chapters,
    landing,
    references,
  };

  await mkdir(path.join(publicDir, 'data'), { recursive: true });
  await writeFile(path.join(publicDir, 'data', 'site.json'), JSON.stringify(site));
  await writeFile(path.join(publicDir, 'mathjax.css'), `${adaptor.textContent(MathJax.chtmlStylesheet())}\n`);
  const fontsSource = path.join(path.dirname(require.resolve('mathjax')), 'output', 'chtml', 'fonts', 'woff-v2');
  await mkdir(path.join(publicDir, 'mathjax', 'fonts'), { recursive: true });
  await cp(fontsSource, path.join(publicDir, 'mathjax', 'fonts', 'woff-v2'), { recursive: true });

  const unresolvedTotal = unresolvedLinks.reduce((sum, entry) => sum + entry.names.length, 0);
  for (const entry of unresolvedLinks) {
    for (const name of entry.names) fail(`${entry.file}: [[${name}]] is not an exported declaration`);
  }
  await writeFile(path.join(siteRoot, 'data', 'reader-report.json'), `${JSON.stringify({
    generatedAt: site.generatedAt, errors, warnings, pending, unresolvedLinks: unresolvedTotal,
  }, null, 2)}\n`);
  const report = [
    `# Reader build report (${site.generatedAt})`,
    '',
    `## Errors (${errors.length})`,
    '',
    ...errors.map(message => `- ${message}`),
    '',
    `## Links to chapters not written yet (${pending.length})`,
    '',
    ...pending.map(message => `- ${message}`),
    '',
    `## Warnings (${warnings.length})`,
    '',
    ...warnings.map(message => `- ${message}`),
    '',
    '# Unresolved [[node links]] by chapter',
    '',
    ...unresolvedLinks.flatMap(entry => [`## ${entry.file}`, ...entry.names.map(name => `- ${name}`), '']),
  ];
  await writeFile(path.join(siteRoot, 'data', 'reader-warnings.md'), `${report.join('\n')}\n`);

  console.log(`site data: ${nodes.length} nodes, ${phases.length} phases, ${chapters.length} chapters, `
    + `${references.length} references (nodes from ${site.origin.nodes}, chapters from ${site.origin.chapters})`);
  console.log(`wrote ${path.relative(readerDir, path.join(publicDir, 'data', 'site.json'))}`);
  const unresolvedCount = unresolvedLinks.reduce((sum, entry) => sum + entry.names.length, 0);
  if (warnings.length || unresolvedCount) {
    console.log(`${warnings.length} warning${warnings.length === 1 ? '' : 's'}, ${unresolvedCount} unresolved node link`
      + `${unresolvedCount === 1 ? '' : 's'}; details in ${describePath(path.join(siteRoot, 'data', 'reader-warnings.md'))}`);
  }
  if (pending.length) console.log(`${pending.length} link${pending.length === 1 ? '' : 's'} to chapters not written yet`);
  if (errors.length) {
    console.error(`site data: ${errors.length} error${errors.length === 1 ? '' : 's'}; see data/reader-report.json`);
    process.exitCode = 1;
  }
}

await main();
