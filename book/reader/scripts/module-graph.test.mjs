import assert from 'node:assert/strict';
import { mkdtemp, mkdir, writeFile, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { buildModuleGraph } from './module-graph.mjs';

test('the merged graph includes both programs and their cross-library imports', async () => {
  const root = await mkdtemp(path.join(tmpdir(), 'fluid-book-graph-'));
  try {
    const sources = {
      BoussinesqBlowup: '', EulerBlowup: 'import BoussinesqBlowup',
      AffineCore: 'import BoussinesqBlowup', Core: '',
      NavierStokes: 'import Core', Euler: 'import Core\nimport NavierStokes',
    };
    for (const [name, source] of Object.entries(sources)) {
      await writeFile(path.join(root, `${name}.lean`), source);
    }
    await mkdir(path.join(root, 'Euler'));
    await writeFile(path.join(root, 'Euler', 'Step.lean'), 'import Euler\n');
    await mkdir(path.join(root, 'NavierStokes', 'Nonuniqueness'), { recursive: true });
    await writeFile(path.join(root, 'NavierStokes', 'Nonuniqueness.lean'), 'import Core\n');
    await writeFile(path.join(root, 'NavierStokes', 'Nonuniqueness', 'Step.lean'), 'import Core\n');
    const graph = await buildModuleGraph(root);
    const nodes = new Map(graph.map(node => [node.id, node]));
    assert.equal(nodes.size, 7);
    assert.equal(nodes.has('NavierStokes.Nonuniqueness'), false);
    assert.equal(nodes.has('NavierStokes.Nonuniqueness.Step'), false);
    assert.equal(nodes.get('BoussinesqBlowup').part, 'alpoge-buckmaster');
    assert.equal(nodes.get('Euler.Step').part, 'openai');
    assert.deepEqual(nodes.get('Euler').dependencies, ['Core', 'NavierStokes']);
    assert.deepEqual(nodes.get('EulerBlowup').dependencies, ['BoussinesqBlowup']);
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});
