#!/usr/bin/env python3
"""The data files of the `precomputed%` literals (NavierStokes/Nonuniqueness/Precomputed.lean).

The literal of the declaration `d` of the module `NavierStokes.Nonuniqueness.A.B.M` is stored in
`NavierStokes/Nonuniqueness/Data/A/B/M/d.bin`: its value in little-endian bytes, pinned in the
source by its size and `ByteArray.hash` (MurmurHash64A with seed 11, as `lean_hash` below computes
it).

  python3 scripts/precomputed.py mark MODULE...     give the literal sites of the modules their
      precomputed% form, with the pins of the existing files (0 0x0 where there is none)
  python3 scripts/precomputed.py write MODULE...    compute every precomputed% literal of the
      modules with Lean, write its file and put the new size and hash into the source
  python3 scripts/precomputed.py verify MODULE...   compute them and compare with the files
  python3 scripts/precomputed.py check [MODULE...]  without Lean: the pins in the sources against
      the files, and files of no module (all modules by default)

A MODULE ending in `.` stands for all modules below it, and `-j N` sets the number of Lean
processes (default 8). Run it from the repository root with the imports of the modules built
(`lake build`); every module runs under `nice` with the Lean options of its library. With
PRECOMPUTED_MAX_LOAD=N in the environment, a Lean process starts only while the 1-minute load is
at most N. The generators of the modules pass the text of every module through
`mark(text, module)` before writing it.
"""
import os, re, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# the Lean options of the certificate libraries in the default (kernel) profile, see lakefile.lean
LEAN_ARGS = ['-j1', '-Dpp.unicode.fun=true', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
             '-Dweak.linter.mathlibStandardSet=true', '-DwarningAsError=true',
             '-Dweak.cega.nativeCertificates=false']
# a site: `precomputed% SIZE HASH`, or one of the node commands that write one, ending in SIZE HASH
SITE = re.compile(r'precomputed% (\d+) (0x[0-9a-f]+)|'
                  r'^(?:even_table_node|odd_table_node|vel_cross_node) .* (\d+) (0x[0-9a-f]+)$',
                  re.M)
PIN = re.compile(r'(\d+) (0x[0-9a-f]+)')

_M, _MASK = 0xc6a4a7935bd1e995, (1 << 64) - 1

def lean_hash(data: bytes) -> int:
    """`ByteArray.hash`: MurmurHash64A of the bytes with seed 11."""
    h = (11 ^ (len(data) * _M)) & _MASK
    whole = len(data) // 8
    for i in range(whole):
        k = (int.from_bytes(data[8 * i:8 * i + 8], 'little') * _M) & _MASK
        k = ((k ^ (k >> 47)) * _M) & _MASK
        h = ((h ^ k) * _M) & _MASK
    tail = data[8 * whole:]
    if tail:
        h = ((h ^ int.from_bytes(tail, 'little')) * _M) & _MASK
    h = ((h ^ (h >> 47)) * _M) & _MASK
    return h ^ (h >> 47)

LIBRARY = ['NavierStokes', 'Nonuniqueness']
DATA = os.path.join(ROOT, *LIBRARY, 'Data')

def data_dir(module: str):
    """The folder of the data files of `NavierStokes.Nonuniqueness.A.B.M`,
    `NavierStokes/Nonuniqueness/Data/A/B/M`, as `dataFile` in Precomputed.lean has it; None for a
    module outside `NavierStokes.Nonuniqueness`."""
    parts = module.split('.')
    if parts[:len(LIBRARY)] != LIBRARY:
        return None
    return os.path.join(DATA, *parts[len(LIBRARY):])

def data_file(module: str, decl: str) -> str:
    d = data_dir(module)
    if d is None:
        raise ValueError(f'{module} is not below {".".join(LIBRARY)}')
    return os.path.join(d, decl + '.bin')

def pin_of(path: str):
    data = open(path, 'rb').read()
    return len(data), '0x%016x' % lean_hash(data)

def pins(module: str, decl: str) -> str:
    """`SIZE HASH` of the file of `decl` in `module`, or `0 0x0` before it is written."""
    path = data_file(module, decl)
    return '%d %s' % pin_of(path) if os.path.exists(path) else '0 0x0'

# the literal sites that `mark` gives their precomputed% form: a definition whose body is one of the
# three literal terms (possibly already behind `precomputed% SIZE HASH`), and the node commands
DIRECT = re.compile(r'^def (\w+) : (ℕ|Nat) :=(?: precomputed% \d+ 0x[0-9a-f]+)?(\n\s+| )'
                    r'(nat_literal%|nat_literal_priv%|computed_nat%) ', re.M)
NODE = re.compile(r'^(even_table_node|odd_table_node|vel_cross_node)((?: \w+)? (\d+) (\d+))'
                  r'(?: \d+ 0x[0-9a-f]+)?$', re.M)
NODE_LITERAL = {'even_table_node': 'evenTabLitP{p}N{i}', 'odd_table_node': 'oddTabLitP{p}N{i}',
                'vel_cross_node': 'velCrossLitP{p}N{i}'}
LOADER = 'NavierStokes.Nonuniqueness.Precomputed'

def mark(text: str, module: str) -> str:
    """The module text with every literal site in its precomputed% form, with the pins of the
    current data files (`0 0x0` where there is none yet). Definitions whose body is a literal term
    get `precomputed% SIZE HASH` after `:=` and the term on the next line; the node commands get
    `SIZE HASH` appended; a module with definition sites imports the loader, also at the meta level
    so that `-Dweak.precomputed.mode` is registered."""
    def direct(m):
        indent = m.group(3)[1:] if m.group(3) != ' ' else '  '
        pin = pins(module, m.group(1))
        return f'def {m.group(1)} : {m.group(2)} := precomputed% {pin}\n{indent}{m.group(4)} '
    def node(m):
        decl = NODE_LITERAL[m.group(1)].format(p=m.group(3), i=m.group(4))
        return f'{m.group(1)}{m.group(2)} {pins(module, decl)}'
    out = NODE.sub(node, DIRECT.sub(direct, text))
    if DIRECT.search(text):
        lines = out.split('\n')
        publics = [i for i, l in enumerate(lines) if l.startswith('public import ')]
        if not publics:
            raise ValueError(f'{module}: no public import to put the loader after')
        meta = 'public meta import' if any(l.startswith('public meta import ') for l in lines) \
            else 'meta import'
        want = [f'public import {LOADER}', f'{meta} {LOADER}']
        if want[1] not in lines and f'public meta import {LOADER}' in lines:
            want[1] = f'public meta import {LOADER}'
        lines[publics[-1] + 1:publics[-1] + 1] = [w for w in want if w not in lines]
        out = '\n'.join(lines)
    return out

def source(module: str) -> str:
    return os.path.join(ROOT, *module.split('.')) + '.lean'

def modules(args):
    """The modules named by `args`, each once; a name ending in `.` stands for all modules below
    it. An unknown module or an empty prefix is an error."""
    out = []
    for a in args:
        if not a.endswith('.'):
            if not os.path.exists(source(a)):
                sys.exit(f'no module {a}')
            out.append(a)
            continue
        base = os.path.join(ROOT, *a[:-1].split('.'))
        found = []
        for d, _, files in sorted(os.walk(base)):
            for f in sorted(files):
                if f.endswith('.lean'):
                    rel = os.path.relpath(os.path.join(d, f[:-5]), ROOT)
                    found.append(rel.replace(os.sep, '.'))
        if not found:
            sys.exit(f'no modules below {a}')
        out += found
    return list(dict.fromkeys(out))

def sites(module: str):
    """The pins `(size, hash)` of the sites of a module, in source order."""
    text = open(source(module), encoding='utf-8').read()
    return [(int(m.group(1) or m.group(3)), m.group(2) or m.group(4)) for m in SITE.finditer(text)]

def run_lean(module: str, mode: str):
    while os.getloadavg()[0] > float(os.environ.get('PRECOMPUTED_MAX_LOAD', 'inf')):
        time.sleep(30)
    rel = os.path.relpath(source(module), ROOT)
    env = dict(os.environ, OMP_NUM_THREADS='4', OPENBLAS_NUM_THREADS='4', MKL_NUM_THREADS='4')
    r = subprocess.run(['nice', '-n', '10', 'lake', 'env', 'lean'] + LEAN_ARGS +
                       [f'-Dweak.precomputed.mode={mode}', rel],
                       cwd=ROOT, env=env, capture_output=True, text=True, timeout=4 * 3600)
    return module, r.returncode, r.stdout + r.stderr

def site_at(text: str, line: int, col: int, module: str):
    """The site that Lean logged at line `line`, column `col` (lines from 1, columns in code points
    from 0): its declaration and the span of its `SIZE HASH` in `text`. The site must start there,
    as `precomputed%` or as a node command, and its pins must be on that line."""
    lines = text.split('\n')
    start = sum(len(l) + 1 for l in lines[:line - 1])
    here = lines[line - 1][col:]
    if here.startswith('precomputed% '):
        m = MARKED.match(lines[line - 1])
        if not m or col != lines[line - 1].index('precomputed% '):
            raise ValueError(f'{module}:{line}: not a definition site')
        decl = m.group(1)
    else:
        m = NODE.match(here) if col == 0 else None
        if not m:
            raise ValueError(f'{module}:{line}:{col}: no site there')
        decl = NODE_LITERAL[m.group(1)].format(p=m.group(3), i=m.group(4))
    pins_ = list(PIN.finditer(lines[line - 1]))
    if not pins_:
        raise ValueError(f'{module}:{line}: no pins on the line')
    p = pins_[0] if here.startswith('precomputed% ') else pins_[-1]
    return decl, (start + p.start(), start + p.end())

LOG = re.compile(r'^precomputed% (\S+):(\d+):(\d+) (\S+) (\d+) (0x[0-9a-f]+)$', re.M)

def imports(module: str):
    text = open(source(module), encoding='utf-8').read()
    return set(re.findall(r'^(?:public )?(?:meta )?import (\S+)$', text, re.M))

def layers(mods):
    """The modules in dependency order: a module comes in a later layer than every module of `mods`
    it imports, so that its literals are computed from the new oleans of those."""
    left, done, out = list(mods), set(), []
    while left:
        layer = [m for m in left if not (imports(m) & (set(left) - {m}))]
        if not layer:
            raise ValueError('import cycle among the modules')
        out.append(layer)
        left = [m for m in left if m not in layer]
    return out

def compute(mode: str, mods, jobs: int) -> int:
    """Run `mode` over the modules, layer by layer (`lake build` of a layer before the next in
    write mode). Lean logs one line per site it computed; a module whose lines do not match its
    sites one to one failed even if Lean did not (for instance without the `meta import` that
    registers the option, when every site is just read)."""
    for module in mods:
        names = [n for n, _ in named_sites(module)[0]]
        dup = sorted({n for n in names if names.count(n) > 1})
        if dup:
            sys.exit(f'{module}: several sites of {", ".join(dup)}')
    failed = 0
    for layer in layers(mods):
        with ThreadPoolExecutor(jobs) as ex:
            for module, rc, out in ex.map(lambda m: run_lean(m, mode), layer):
                logged = LOG.findall(out)
                text = open(source(module), encoding='utf-8').read()
                try:
                    found = [site_at(text, int(l), int(c), module) + ((int(sz), h, path),)
                             for _, l, c, path, sz, h in logged]
                    decls = [d for d, _, _ in found]
                    want = sorted(n for n, _ in named_sites(module)[0])
                    ok = rc == 0 and sorted(decls) == want and \
                        all(os.path.basename(path) == d + '.bin' for d, _, (_, _, path) in found)
                except ValueError as e:
                    ok, out = False, f'{e}\n{out}'
                if not ok:
                    failed += 1
                    print(f'{module}: FAILED ({len(logged)} lines for {len(sites(module))} sites)'
                          f'\n{out}', flush=True)
                    continue
                if mode == 'write':
                    for _, (a, b), (size, h, _) in sorted(found, key=lambda f: -f[1][0]):
                        text = text[:a] + f'{size} {h}' + text[b:]
                    open(source(module), 'w', encoding='utf-8').write(text)
                    print(f'{module}: wrote {len(found)}', flush=True)
                else:
                    print(f'{module}: {len(found)} verified', flush=True)
        if mode == 'write' and not failed:
            subprocess.run(['nice', '-n', '10', 'lake', 'build'] + layer, cwd=ROOT, check=True)
    return 1 if failed else 0

MARKED = re.compile(r'^def (\w+) : (?:ℕ|Nat) := precomputed% (\d+) (0x[0-9a-f]+)$', re.M)

def named_sites(module: str):
    """The declarations of the sites of a module with their pins, and the number of sites (by
    SITE) that are neither a definition site nor a node command."""
    text = open(source(module), encoding='utf-8').read()
    named = [(m.group(1), (int(m.group(2)), m.group(3))) for m in MARKED.finditer(text)]
    for m in NODE.finditer(text):
        pin = PIN.search(m.group(0), len(m.group(1)) + len(m.group(2)))
        if pin:
            decl = NODE_LITERAL[m.group(1)].format(p=m.group(3), i=m.group(4))
            named.append((decl, (int(pin.group(1)), pin.group(2))))
    return named, len(sites(module)) - len(named)

def check(mods, full: bool) -> int:
    """Compare the pins of every site with its file, by declaration name; report sites of the same
    name, unrecognised sites, files of no site and, for the whole inventory (`full`), data
    directories of no module with sites."""
    bad = 0
    paths = {}
    for module in mods:
        d = data_dir(module)
        if d is not None and os.path.isdir(d):
            paths[module] = [os.path.join(d, f) for f in os.listdir(d) if f.endswith('.bin')]
    every = [f for fs in paths.values() for f in fs]
    with ProcessPoolExecutor(8) as ex:
        pinned = dict(zip(every, ex.map(pin_of, every, chunksize=64)))
    for module in mods:
        named, other = named_sites(module)
        files = {os.path.basename(f)[:-4]: pinned[f] for f in paths.get(module, [])}
        problems = [f'{other} sites not recognised'] if other else []
        names = [n for n, _ in named]
        problems += [f'{n}: {names.count(n)} sites' for n in sorted(set(names))
                     if names.count(n) > 1]
        for n, pin in named:
            if n not in files:
                problems.append(f'{n}: no file')
            elif files[n] != pin:
                problems.append(f'{n}: pin {pin[0]} {pin[1]}, file {files[n][0]} {files[n][1]}')
        problems += [f'{n}.bin: no site' for n in sorted(set(files) - set(names))]
        if problems:
            bad += 1
            print(f'{module}: ' + '; '.join(problems))
    known = {data_dir(m) for m in mods}
    for d, _, files in os.walk(DATA) if full else []:
        if any(f.endswith('.bin') for f in files) and d not in known:
            bad += 1
            print(f'{os.path.relpath(d, ROOT)}: no such module with sites')
    print(f'{len(mods)} modules, {bad} with problems')
    return 1 if bad else 0

def main(argv):
    jobs = 8
    if '-j' in argv:
        k = argv.index('-j')
        jobs = int(argv[k + 1])
        del argv[k:k + 2]
    if not argv or argv[0] not in ('mark', 'write', 'verify', 'check'):
        print(__doc__)
        return 2
    if argv[0] == 'mark':
        for module in modules(argv[1:]):
            text = open(source(module), encoding='utf-8').read()
            new = mark(text, module)
            if new != text:
                open(source(module), 'w', encoding='utf-8').write(new)
                print(f'{module}: {len(sites(module))} sites')
        return 0
    if argv[0] == 'check':
        if argv[1:]:
            return check(modules(argv[1:]), full=False)
        return check([m for m in modules(['NavierStokes.']) if sites(m)], full=True)
    return compute(argv[0], modules(argv[1:]), jobs)

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
