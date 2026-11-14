import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import test from 'node:test';
import ts from 'typescript';

const source = await readFile(new URL('../src/routes.ts', import.meta.url), 'utf8');
const { outputText } = ts.transpileModule(source, {
  compilerOptions: { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 },
});
// The transpiled router runs from a data URL, so give its JSON import an absolute module URL.
const aliasesText = await readFile(new URL('../src/chapter-aliases.json', import.meta.url), 'utf8');
const aliasModule = `export default JSON.parse(${JSON.stringify(aliasesText)});`;
const aliasUrl = `data:text/javascript;base64,${Buffer.from(aliasModule).toString('base64')}`;
const aliasImport = /(['"])\.\/chapter-aliases\.json\1/;
assert.match(outputText, aliasImport);
const moduleText = outputText.replace(aliasImport, JSON.stringify(aliasUrl));
const { chapterPath, graphPath, nodePath, parseRoute } = await import(
  `data:text/javascript;base64,${Buffer.from(moduleText).toString('base64')}`);

test('declaration links preserve question marks, primes and Unicode', () => {
  for (const id of ['boussinesq_smooth_force_blowup', 'EulerBlowup.Ring3D.statementAt_rescale',
    'BoussinesqBlowup.S6.theoremH', 'Cm24.foo?', "BoussinesqBlowup.theorem01''", 'AffineCore.θ₀']) {
    assert.deepEqual(parseRoute(`#${nodePath(id)}`), { kind: 'node', id });
  }
  assert.deepEqual(parseRoute('#/node/EulerBlowup.%CE%B1%3F'), { kind: 'node', id: 'EulerBlowup.α?' });
  assert.deepEqual(parseRoute('#/node/%invalid'), { kind: 'node', id: '%invalid' });
});

test('chapter routes carry heading and figure anchors', () => {
  assert.deepEqual(parseRoute('#/'), { kind: 'landing' });
  assert.deepEqual(parseRoute(''), { kind: 'landing' });
  assert.deepEqual(parseRoute(`#${chapterPath('what-is-proved')}`), {
    kind: 'chapter', slug: 'what-is-proved', heading: undefined,
  });
  assert.deepEqual(parseRoute('#/chapter/what-is-proved/figure-ch01-comparator'), {
    kind: 'chapter', slug: 'what-is-proved', heading: 'figure-ch01-comparator',
  });
  assert.deepEqual(parseRoute(`#${chapterPath('the-ring-tower', 'a heading/with α?')}`), {
    kind: 'chapter', slug: 'the-ring-tower', heading: 'a heading/with α?',
  });
});

test('graph and reference routes', () => {
  assert.deepEqual(parseRoute('#/graph'), { kind: 'graph', view: 'modules', selected: undefined });
  for (const view of ['modules', 'declarations']) {
    const selected = 'EulerBlowup.α?';
    assert.deepEqual(parseRoute(`#${graphPath(view, selected)}`), { kind: 'graph', view, selected });
  }
  assert.deepEqual(parseRoute('#/references'), { kind: 'references', key: undefined });
  assert.deepEqual(parseRoute('#/references/alpoge_buckmaster'), { kind: 'references', key: 'alpoge_buckmaster' });
  assert.deepEqual(parseRoute('#/chapter/references'), { kind: 'references', key: undefined });
  assert.deepEqual(parseRoute('#/nowhere'), { kind: 'missing', path: '/nowhere' });
});
