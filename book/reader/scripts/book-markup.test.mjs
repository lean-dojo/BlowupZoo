import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import test from 'node:test';
import MarkdownIt from 'markdown-it';
import ts from 'typescript';
import { containerRule, detailsAndPassagesRule, glossaryRule, mergeGlossary } from './book-markup.mjs';

const slugify = text => text.toLowerCase().replace(/[^\w\s-]/g, '').trim().replace(/[\s_]+/g, '-') || 'section';
const glossary = new Map([['c04.q', { label: '$q$', text: 'The profile.', file: 'ch04.json' }]]);

function markdown() {
  const md = new MarkdownIt({ html: true });
  md.inline.ruler.before('link', 'glossary', glossaryRule);
  md.block.ruler.before('fence', 'book_container', containerRule, { alt: ['paragraph', 'reference', 'blockquote', 'list'] });
  md.core.ruler.push('heading_ids', state => {
    for (const [index, token] of state.tokens.entries()) {
      if (token.type === 'heading_open') token.attrSet('id', slugify(state.tokens[index + 1].content));
    }
  });
  md.core.ruler.push('details_and_passages', detailsAndPassagesRule(slugify, glossary));
  md.renderer.rules.book_container_open = (tokens, index) => tokens[index].info === 'details'
    ? `<details id="${tokens[index].attrGet('id')}"><summary>${tokens[index].meta.title}</summary>` : '<div class="plain-box">';
  md.renderer.rules.book_container_close = (tokens, index) => tokens[index].info === 'details' ? '</details>' : '</div>';
  md.renderer.rules.glossary = (tokens, index) => `<gloss ${tokens[index].content}>`;
  return md;
}

function parse(text) {
  const env = { where: 'test.md' };
  const tokens = markdown().parse(text, env);
  return { env, tokens, types: tokens.map(token => token.type) };
}

test('plain and details containers wrap ordinary block content', () => {
  const text = '::: plain\nIn words.\n:::\n\n## Step\n\n::: details Proof of Lemma 4.1\n\n'
    + 'Text with [x](#/y).\n\n```lean\n-- from A.B\ntheorem t : True := trivial\n```\n\n| a | b |\n|---|---|\n| {{c04.q}} | 2 |\n\n:::\n\nAfter.\n';
  const { env, tokens, types } = parse(text);
  assert.equal(env.markupErrors, undefined);
  const open = tokens.filter(token => token.type === 'book_container_open');
  assert.deepEqual(open.map(token => token.info), ['plain', 'details']);
  assert.equal(open[1].meta.title, 'Proof of Lemma 4.1');
  assert.equal(open[1].attrGet('id'), 'details-proof-of-lemma-41');
  // The fence and the table are parsed inside the details block.
  const start = types.indexOf('book_container_open', types.indexOf('book_container_open') + 1);
  const end = types.lastIndexOf('book_container_close');
  assert.ok(types.indexOf('fence') > start && types.indexOf('fence') < end);
  assert.ok(types.indexOf('table_open') > start && types.indexOf('table_close') < end);
  assert.equal(tokens.find(token => token.type === 'fence').content.split('\n')[0], '-- from A.B');
  const html = markdown().render(text, {});
  assert.match(html, /<div class="plain-box"><p>In words.<\/p>\n<\/div>/);
  assert.match(html, /<td><gloss c04.q><\/td>/);
  assert.match(html, /<p>After.<\/p>/);
});

test('passages carry the details anchor and the hidden flag', () => {
  const { env } = parse('Intro.\n\n## Step one\n\nVisible {{c04.q}} text.\n\n::: details Heavy algebra\n\nFolded text.\n\n:::\n\nBack out.\n');
  assert.deepEqual(env.passages, [
    { anchor: '', section: '', text: 'Intro.', hidden: false },
    { anchor: 'step-one', section: 'Step one', text: 'Visible q text.', hidden: false },
    { anchor: 'details-heavy-algebra', section: 'Heavy algebra', text: 'Folded text.', hidden: true },
    { anchor: 'step-one', section: 'Step one', text: 'Back out.', hidden: false },
  ]);
});

test('repeated details titles get numbered ids', () => {
  const { tokens } = parse('::: details Proof\nA\n:::\n\n::: details Proof\nB\n:::\n');
  assert.deepEqual(tokens.filter(token => token.type === 'book_container_open').map(token => token.attrGet('id')),
    ['details-proof', 'details-proof-2']);
});

test('nesting, unknown kinds, missing titles and unclosed containers are reported', () => {
  assert.match(parse('::: details A\n::: plain\nx\n:::\n:::\n').env.markupErrors.join('\n'), /inside another container/);
  assert.match(parse('::: note\nx\n:::\n').env.markupErrors.join('\n'), /unknown container ::: note/);
  assert.match(parse('::: details\nx\n:::\n').env.markupErrors.join('\n'), /needs a title/);
  assert.match(parse('::: plain\nx\n').env.markupErrors.join('\n'), /never closed/);
});

test('glossary markers work in lists and tables but not in code spans', () => {
  const html = markdown().render('- item {{c04.q}}\n- `{{c04.q}}`\n\n| {{c04.q}} |\n|---|\n| x |\n', {});
  assert.match(html, /<li>item <gloss c04.q><\/li>/);
  assert.match(html, /<code>\{\{c04.q\}\}<\/code>/);
  assert.match(html, /<th><gloss c04.q><\/th>/);
  assert.doesNotMatch(markdown().renderInline('a {{}} b', {}), /gloss/);
});

test('glossary files merge; duplicates and malformed entries are errors', () => {
  const { glossary: merged, errors } = mergeGlossary([
    { file: 'ch04.json', entries: { 'c04.q': { label: '$q$', text: 'Profile.' }, _comment: 'ignored' } },
    { file: 'ch05.json', entries: { 'c04.q': { label: 'q', text: 'Again.' }, 'c05.Bad': { label: 'x', text: 'y' },
      'c05.empty': { label: '', text: 'y' } } },
  ]);
  assert.deepEqual([...merged.keys()], ['c04.q', 'c05.Bad']);
  assert.equal(merged.get('c04.q').file, 'ch04.json');
  assert.equal(errors.length, 3);
  assert.match(errors.join('\n'), /c04\.q is also defined in ch04\.json/);
  assert.match(errors.join('\n'), /"c05\.Bad" is not cNN\.key/);
  assert.match(errors.join('\n'), /c05\.empty needs a non-empty label and text/);
});

test('passage search finds folded text and marks the match', async () => {
  const source = await readFile(new URL('../src/passages.ts', import.meta.url), 'utf8');
  const { outputText } = ts.transpileModule(source, {
    compilerOptions: { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 },
  });
  const { searchPassages } = await import(`data:text/javascript;base64,${Buffer.from(outputText).toString('base64')}`);
  const long = `${'x '.repeat(80)}the vortex ring stretches ${'y '.repeat(80)}`;
  const chapters = [
    { slug: 'the-story-without-equations', number: '00', passages: [{ anchor: '', section: '', text: 'No match.', hidden: false }] },
    { slug: 'b', number: '04', passages: [{ anchor: 'details-proof', section: 'Proof', text: long, hidden: true }] },
  ];
  const [hit, ...rest] = searchPassages(chapters, 'Vortex Ring');
  assert.equal(rest.length, 0);
  assert.equal(hit.anchor, 'details-proof');
  assert.ok(hit.hidden);
  assert.equal(hit.snippet.slice(hit.matchStart, hit.matchEnd), 'vortex ring');
  assert.ok(hit.snippet.startsWith('…') && hit.snippet.endsWith('…'));
  // Words in another order still match; the snippet marks the first word.
  const [words] = searchPassages(chapters, 'ring vortex');
  assert.equal(words.snippet.slice(words.matchStart, words.matchEnd), 'ring');
  assert.deepEqual(searchPassages(chapters, 'no'), []);
});
