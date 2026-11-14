import { readdir, readFile } from 'node:fs/promises';
import path from 'node:path';
import { existsSync } from 'node:fs';

// Read only the import header. Nested comments can contain examples of imports; neither those
// examples nor strings in later declarations belong in the module graph.
export function moduleImports(source) {
  let offset = 0;
  function token() {
    for (;;) {
      const space = /^\s+/.exec(source.slice(offset));
      if (space) { offset += space[0].length; continue; }
      if (source.startsWith('--', offset)) {
        const end = source.indexOf('\n', offset);
        offset = end < 0 ? source.length : end + 1;
        continue;
      }
      if (!source.startsWith('/-', offset)) break;
      let depth = 1;
      offset += 2;
      while (offset < source.length && depth) {
        if (source.startsWith('/-', offset)) { depth++; offset += 2; }
        else if (source.startsWith('-/', offset)) { depth--; offset += 2; }
        else offset++;
      }
      if (depth) throw new Error('Unclosed comment in a Lean module header');
    }
    const word = /^[\p{L}_][\p{L}\p{N}_'.]*/u.exec(source.slice(offset));
    if (!word) return '';
    offset += word[0].length;
    return word[0];
  }
  const imports = [];
  for (let word = token(); word; word = token()) {
    if (word === 'module' || word === 'prelude') continue;
    let meta = false;
    while (word === 'public' || word === 'meta') {
      meta ||= word === 'meta';
      word = token();
    }
    if (word !== 'import') break;
    let name = token();
    if (name === 'all') name = token();
    if (!name) throw new Error('Missing module name after import');
    imports.push({ name, meta });
  }
  return imports;
}

// The project's libraries: root module, lakefile srcDir relative to the checkout, and the part
// of the book (content/parts.json) whose proof the library carries. The ComparatorChallenges
// statement files are left out, as in tooling/export_atlas.py.
export const PROJECT_ROOTS = [
  { name: 'BoussinesqBlowup', dir: '', part: 'alpoge-buckmaster' },
  { name: 'EulerBlowup', dir: '', part: 'alpoge-buckmaster' },
  { name: 'AffineCore', dir: '', part: 'alpoge-buckmaster' },
  { name: 'Core', dir: '', part: 'openai' },
  { name: 'NavierStokes', dir: '', part: 'openai' },
  { name: 'Euler', dir: '', part: 'openai' },
];

// Hou–Wang–Yang is a separate library inside NavierStokes, outside the two programs
// covered by this book. Do not attribute its modules to the OpenAI part.
const EXCLUDED_MODULES = ['NavierStokes.Nonuniqueness'];
function excludedModule(name) {
  return EXCLUDED_MODULES.some(root => name === root || name.startsWith(`${root}.`));
}

export async function buildModuleGraph(root) {
  async function files(base, directory) {
    const entries = await readdir(path.join(base, directory), { withFileTypes: true });
    const groups = await Promise.all(entries.map(entry => {
      const relative = path.join(directory, entry.name);
      if (excludedModule(relative.replaceAll(path.sep, '.').replace(/\.lean$/, ''))) return [];
      return entry.isDirectory() ? files(base, relative)
        : entry.isFile() && entry.name.endsWith('.lean') ? [relative] : [];
    }));
    return groups.flat();
  }
  const roots = PROJECT_ROOTS.map(entry => entry.name);
  // Each source as its path below the library's srcDir, which names the module, its srcDir and
  // its library's part.
  const sources = (await Promise.all(PROJECT_ROOTS.map(async ({ name, dir, part }) => {
    const base = path.join(root, dir);
    const own = existsSync(path.join(base, `${name}.lean`)) ? [`${name}.lean`] : [];
    const nested = existsSync(path.join(base, name)) ? await files(base, name) : [];
    if (!own.length && !nested.length) throw new Error(`Module graph: no sources for ${name} in ${base}`);
    return [...own, ...nested].map(relative => ({ relative, dir, part }));
  }))).flat().sort((a, b) => a.relative < b.relative ? -1 : a.relative > b.relative ? 1 : 0);
  const modules = await Promise.all(sources.map(async ({ relative, dir, part }) => {
    const id = relative.replaceAll(path.sep, '.').replace(/\.lean$/, '');
    const parts = id.split('.');
    const group = parts.length > 2 ? `${parts[0]}.${parts[1]}` : parts[0];
    const file = path.join(dir, relative);
    const imports = moduleImports(await readFile(path.join(root, file), 'utf8'))
      .filter(entry => !excludedModule(entry.name) &&
        roots.some(prefix => entry.name === prefix || entry.name.startsWith(`${prefix}.`)));
    return {
      id, file: file.replaceAll(path.sep, '/'), group, part,
      dependencies: [...new Set(imports.map(entry => entry.name))],
      metaDependencies: [...new Set(imports.filter(entry => entry.meta).map(entry => entry.name))],
    };
  }));
  const byId = new Map(modules.map(module => [module.id, module]));
  const visiting = new Set();
  const done = new Set();
  function visit(id) {
    if (!byId.has(id)) throw new Error(`Module graph has a missing import: ${id}`);
    if (visiting.has(id)) throw new Error(`Module graph has an import cycle at ${id}`);
    if (done.has(id)) return;
    visiting.add(id);
    byId.get(id).dependencies.forEach(visit);
    visiting.delete(id);
    done.add(id);
  }
  modules.forEach(module => visit(module.id));
  return modules;
}
