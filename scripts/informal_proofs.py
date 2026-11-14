#!/usr/bin/env python3
"""Informal proofs: a proof of a main theorem in words, tied to the Lean declarations that prove
each step, with the share of the theorem's dependency closure that each section covers.

  python3 scripts/informal_proofs.py             check the sources and write literature/informal/*.pdf
  python3 scripts/informal_proofs.py --check     build in a temporary folder and compare
  python3 scripts/informal_proofs.py --data      check the sources only, without pandoc, LuaLaTeX or dot
  python3 scripts/informal_proofs.py --relocate  follow the Lean lines that moved, in the sources, then go on
  python3 scripts/informal_proofs.py --graph NAME=REPORT --export EXPORT
                                                 read a run of tooling/graph and write the closure of NAME
  python3 scripts/informal_proofs.py --uncovered 30   list the largest parts that no section covers

The input is literature/informal/<name>/, one folder per proof (literature/README.md describes it):

  proof.json     the title, and the paper with the sha256 and the page count of its PDF
  roots.tsv      the main theorems, as a roots file of tooling/graph
  NN-*.md        the sections, in the order of their names: Markdown with formulas between `$`
  lemmas.json    the key lemmas of the appendix: a statement in words, the Lean declarations, and one
                 row per clause with the Lean text that states it, a grade and a reason
  closure.tsv    the declarations that the main theorems use, with their lines and dominators
  uses.tsv       which files of the closure use which

The last two are written by --graph from a run of tooling/graph with the roots file of the proof.
The output is literature/informal/<name>.pdf and MANIFEST.json.

A section is ordinary Markdown, and four kinds of links in it are checked.

* A Lean declaration: [`Full.name`](../../../Euler/Mean.lean#L171), the name in code and the file
  with the line where the declaration starts. A file of LeanPDE, SymLean or FloatLib is named by
  its address on GitHub. The file must declare the name on that line; in running text the name may
  be the last components of the full name. The title "outside" marks a declaration that the main
  theorems do not use, and a link without it must be in the closure.
* A place in the paper: [Lemma 3.2, p. 17](<url of the PDF>#page=17). The words end with the
  page, `p. 17` or `pp. 17–19`, which must agree with the address and lie in the PDF. With the PDF
  at hand, every equation number, theorem, proposition, lemma, corollary and figure that the words
  name must be on these pages, and the sections they name (`§3.4`) must contain them.
* A section of the proof: [the mean inverse](05-mean.md) prints as "the mean inverse (Section 5)",
  and [§](05-mean.md) as "Section 5".
* A lemma of the appendix: [§](lemmas.json#lemma-3-2a) prints as "Statement A.3".

Three paragraphs of a section have a fixed beginning.

* `**Lean.**` lists the declarations that prove the step, by full name; the PDF prints the file
  and the line of each. These are the declarations that the section covers by name: the coverage
  table counts the lines behind them, which are the lines that the main theorems reach only through
  them (the dominators of tooling/graph). The title "alone" counts the declaration without what is
  behind it, and a main theorem is always counted so. A declaration is in one `**Lean.**` paragraph.
* `**Code.**` lists the folders and files that the section describes, as links. The coverage table
  counts the declarations and lines of the closure in them. A file belongs to the longest path
  that contains it.
* `**Lean statement.**` prints the statement of each declaration it links, cut from the Lean file:
  a theorem up to the `:=` that ends its statement, a definition or a structure whole, with the
  `variable` commands in scope that bind a name it uses.

A line `<!-- figure -->` is replaced by the figure of the steps, which Graphviz draws from the
closure: a box for each section with a `**Code.**` paragraph, with its lines, and an arrow where the
files of one use the files of another. A line `<!-- coverage -->` is replaced by the coverage
tables. The appendix is printed from lemmas.json after the last section.

Before it writes anything the script checks the sources and stops with a list of what failed:
every link, every Lean quote of the appendix (it starts on the line the row cites, as on the
statement sheets), the words of every row (a literal part of the statement in words), the grades,
and that closure.tsv and uses.tsv belong to the roots file. It cannot check a grade, or that a
section says what its declarations prove.

It needs pandoc (the PANDOC variable, else pandoc on PATH), LuaLaTeX with the Latin Modern and
DejaVu fonts, and `dot` of Graphviz; for the labels of the paper, the PDF as <pdf>.pdf in a
--pdf-dir (or in literature/ or .lake/overlay-pdf) and pdftotext. A PDF or a checkout of LeanPDE
that is missing is reported and its links are not checked; --strict makes that a failure. The
build is reproducible, as for the statement sheets, whose code this script imports: --check fails
when the text that pandoc would read differs from the one MANIFEST.json records, or, with the
tools of the manifest, when the PDF bytes differ. The build stops when the fonts lack a character,
when a line or a page is too long, and, with pdftotext, when a page ends with a heading.
"""
import argparse, collections, csv, datetime, hashlib, json, os, re, shutil, subprocess, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from statement_sheets import (BREAK, EPOCH, GITHUB, HEADER, LEGEND, METADATA, ROOT, LeanFile,  # noqa: E402
                              Papers, Tools, build, cell, code, fail, latex, read, rel, squash,
                              squeeze, tally_words)

DATA = os.path.join(ROOT, 'literature', 'informal')
AGAIN = 'run python3 scripts/informal_proofs.py'
GRADES = ['Same', 'Same, different form', 'Better in Lean', 'Less in Lean']
# The libraries of the graph: the label that tooling/graph puts before their files, the prefix of
# their modules, the folder of their checkout, and the address of their files on GitHub.
LIBRARIES = [
    ('LeanPDE', 'PDE', '.lake/packages/LeanPDE', 'https://github.com/Robertboy18/PDEAtlas'),
    ('SymLean', 'CAS', '.lake/packages/SymLean', 'https://github.com/Robertboy18/SymLean'),
    ('FloatLib', 'FloatLib', '.lake/packages/floatlib', 'https://github.com/lean-dojo/FloatLib'),
]
PAGE = dict(METADATA, fontsize='11pt', geometry=['margin=2.6cm', 'footskip=1cm'], toc=True)
PAGE['toc-depth'] = 1
# pandoc gives a figure an `alt` text, which the graphicx of TeX Live 2021 does not know. The
# figure of the steps is given a largest width and a largest height, and keeps its shape. LuaTeX
# copies the information dictionary of an included PDF, and that of the figure holds the time at
# which Graphviz drew it; the copy is left out (bit 8, PTEX.InfoDict), so that two builds write
# the same bytes. The figure fills most of a page, so it floats to a page of its own; placeins
# gives \FloatBarrier, which a section puts before its heading so that the figure stays in the
# section that shows it.
PREAMBLE = r"""
```{=latex}
\setcounter{secnumdepth}{2}
\makeatletter\define@key{Gin}{alt}{}\makeatother
\setkeys{Gin}{keepaspectratio}
\pdfvariable suppressoptionalinfo 8
\usepackage{placeins}
```
"""
# The room that a section asks for at the foot of a page: its heading, the heading of its first
# part and two lines of text. With less, the section starts on the next page.
ROOM = '8\\baselineskip'
LINK = re.compile(r'\[((?:[^\[\]]|\[[^\[\]]*\])*)\]\(([^()\s]+)(?:\s+"([^"]*)")?\)')
LEAN_TARGET = re.compile(r'(.+\.lean)#L(\d+)$')
PAGES = re.compile(r'\bpp?\.\s*(\d+)(?:\s*[–-]\s*(\d+))?\s*$')
EQUATION = re.compile(r'\((?:\d+|[A-Z])\.\d+[a-z]?\)')
NAMED = re.compile(r'\b(Theorem|Proposition|Lemma|Corollary|Figure)\s+((?:\d+|[A-Z])(?:\.\d+)?)')
SECTION = re.compile(r'(?:§\s*|\bSections?\s+|\bAppendix\s+)((?:\d+|[A-Z])(?:\.\d+)?)')
HEADING = re.compile(r'^(\d+|[A-Z])\.(\d+)\.\s+[A-Z]')
CHAPTER = re.compile(r'^(?:(\d+)\.|Appendix ([A-Z])\.)\s+(\S.*)$')
FIXED = ('**Lean.**', '**Lean statement.**', '**Code.**')


def number(count):
    return f'{count:,}'


def where_macro(path, line):
    """The file and line of a Lean text, in the small type of the statement sheets."""
    return latex('\\where{' + f'{path}:{line}' + '}')


def percent(part, whole):
    return f'{100 * part / whole:.1f}%' if whole else '0.0%'


# --- the closure of the main theorems, from tooling/graph -------------------------------------------

def read_roots(path):
    """The names of the `main` rows of a roots file of tooling/graph."""
    rows = [line.split('\t') for line in read(path).split('\n') if line.strip() and not line.startswith('#')]
    return [row[0] for row in rows if len(row) == 3 and row[2].strip() == 'main']


class Closure:
    """closure.tsv and uses.tsv of a proof: the declarations that its main theorems use, each with
    its file, its first line, its number of lines and the nearest declaration that every chain of
    uses from the main theorems to it passes through; and for each file the files it uses."""

    def __init__(self, folder):
        self.rows, self.note, last = [], {}, ''
        path = os.path.join(folder, 'closure.tsv')
        if not os.path.isfile(path):
            fail(f'no {rel(path)}; run tooling/graph with {rel(folder)}/roots.tsv and then --graph')
        for line in read(path).split('\n'):
            if line.startswith('#'):
                found = re.match(r'# (\w+): (.*)$', line)
                if found:
                    self.note[found.group(1)] = found.group(2)
            elif line.strip() and not line.startswith('name\t'):
                name, file, first, lines, parent = line.split('\t')
                last = file or last
                self.rows.append((name, last, int(first), int(lines), -1 if parent == '-' else int(parent)))
        self.by_name = collections.defaultdict(list)
        for index, row in enumerate(self.rows):
            self.by_name[row[0]].append(index)
        self.lines = sum(row[3] for row in self.rows)
        # the lines behind a declaration: its own and those of everything below it
        depth = [None] * len(self.rows)
        for index in range(len(self.rows)):
            chain = []
            while index >= 0 and depth[index] is None:
                chain.append(index)
                index = self.rows[index][4]
            base = depth[index] if index >= 0 else -1
            for step, member in enumerate(reversed(chain), 1):
                depth[member] = base + step
        self.order = sorted(range(len(self.rows)), key=lambda index: -depth[index])
        self.behind = [row[3] for row in self.rows]
        for index in self.order:
            if self.rows[index][4] >= 0:
                self.behind[self.rows[index][4]] += self.behind[index]
        self.files, self.uses = [], {}
        path = os.path.join(folder, 'uses.tsv')
        if not os.path.isfile(path):
            fail(f'no {rel(path)}; run --graph with --export')
        for line in read(path).split('\n'):
            if line.strip() and not line.startswith('#') and not line.startswith('file\t'):
                file, used = line.split('\t')
                self.uses[file] = [int(index) for index in used.split()] if used != '-' else []
                self.files.append(file)

    def find(self, file, name):
        """The row of a declaration, by its file and full name, or None."""
        return next((index for index in self.by_name.get(name, []) if self.rows[index][1] == file), None)


def library_of(module):
    """The label of tooling/graph for the library of a module, and the file of the module."""
    label = next((label for label, prefix, _, _ in LIBRARIES
                  if module == prefix or module.startswith(prefix + '.')), '')
    return (label + '/' if label else '') + module.replace('.', '/') + '.lean'


def write_closure(folder, report, export):
    """Read nodes.tsv of a report of tooling/graph that was made with the roots file of the proof,
    and the export it was made from, and write closure.tsv and uses.tsv."""
    mains = read_roots(os.path.join(folder, 'roots.tsv'))
    nodes, named = [], collections.defaultdict(list)    # the reached nodes; their rows by name
    with open(os.path.join(report, 'nodes.tsv'), encoding='utf-8') as fh:
        rows = csv.reader(fh, delimiter='\t', quoting=csv.QUOTE_NONE)
        head = next(rows)
        at = {column: head.index(column) for column in
              ('name', 'file', 'line', 'lines', 'mask', 'dominator', 'lines_behind')}
        for row in rows:
            if int(row[at['mask']]):
                named[row[at['name']]].append(len(nodes))
                nodes.append((row[at['name']], row[at['file']], int(row[at['line']]), int(row[at['lines']]),
                              int(row[at['mask']]), row[at['dominator']], int(row[at['lines_behind']])))
    for position, name in enumerate(mains):
        found = [nodes[n] for n in named.get(name, [])]
        if len(found) != 1 or found[0][5] != '(root)' or not found[0][4] >> position & 1:
            fail(f'{report} was not made with {rel(folder)}/roots.tsv: {name} is not its main theorem '
                 f'number {position + 1}')
    if any(node[4] >> len(mains) for node in nodes):
        fail(f'{report} was made with more main theorems than {rel(folder)}/roots.tsv has')
    # The report names the dominator of a node. Two instances in two files can have one name, and
    # then the dominator is the one in the file of the node. The lines behind every node, which
    # the report has too, check the tree.
    above = []
    for name, file, _, _, _, dominator, _ in nodes:
        found = named.get(dominator, [])
        if len(found) > 1:
            found = [n for n in found if nodes[n][1] == file]
        if dominator != '(root)' and len(found) != 1:
            fail(f'{report}/nodes.tsv: the dominator {dominator} of {name} is the name of '
                 f'{len(named.get(dominator, []))} nodes')
        above.append(-1 if dominator == '(root)' else found[0])
    behind = [node[3] for node in nodes]
    for n, parent in enumerate(above):
        if parent >= 0:
            behind[parent] += nodes[n][6]
    wrong = [nodes[n][0] for n in range(len(nodes)) if behind[n] != nodes[n][6]]
    if wrong:
        fail(f'{report}/nodes.tsv: the lines behind {wrong[0]} are not those of what it dominates')

    def parent(n):                      # the nearest declaration with lines above a node, or -1
        n = above[n]
        while n >= 0 and not nodes[n][3]:
            n = above[n]
        return n

    kept = sorted((n for n, node in enumerate(nodes) if node[3]), key=lambda n: (nodes[n][1], nodes[n][2], nodes[n][0]))
    if len({(nodes[n][1], nodes[n][0]) for n in kept}) != len(kept):
        fail(f'{report}/nodes.tsv has two declarations with one name in one file')
    index = {n: position for position, n in enumerate(kept)}
    commit = subprocess.run(['git', 'rev-parse', '--short=10', 'HEAD'], cwd=ROOT, capture_output=True,
                            text=True).stdout.strip() or 'unknown'
    changed = subprocess.run(['git', 'status', '--porcelain', '--', '*.lean', 'lakefile.lean',
                              'lake-manifest.json'], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    when = datetime.date.fromtimestamp(os.path.getmtime(os.path.join(report, 'nodes.tsv'))).isoformat()
    out = ['# The declarations that the main theorems of roots.tsv use: the reached declarations of a',
           '# report of tooling/graph, written by scripts/informal_proofs.py --graph. `lines` is the source',
           '# range with the docstring; `dominator` is the row, counted from 0, of the nearest declaration',
           '# that every chain of uses from the main theorems passes through, or `-`; an empty `file` is',
           '# the file of the row above.',
           f'# theorems: {", ".join(mains)}',
           f'# measured: {when}, on the tree of commit {commit}'
           f'{" with changed Lean files" if changed else ""}',
           f'# size: {len(kept)} declarations, {sum(nodes[n][3] for n in kept)} lines',
           'name\tfile\tline\tlines\tdominator']
    last = None
    for n in kept:
        name, file, line, lines = nodes[n][:4]
        out.append(f'{name}\t{"" if file == last else file}\t{line}\t{lines}\t'
                   f'{"-" if parent(n) < 0 else index[parent(n)]}')
        last = file
    with open(os.path.join(folder, 'closure.tsv'), 'w', encoding='utf-8') as fh:
        fh.write('\n'.join(out) + '\n')

    # Which files use which: a search over the constants of the export from the main theorems.
    modules = {}
    with open(os.path.join(export, 'modules.tsv'), encoding='utf-8') as fh:
        rows = csv.reader(fh, delimiter='\t', quoting=csv.QUOTE_NONE)
        next(rows)
        for row in rows:
            modules[int(row[0])] = row[1]
    names, module_of, uses = {}, [], []
    with open(os.path.join(export, 'decls.tsv'), encoding='utf-8') as fh:
        rows = csv.reader(fh, delimiter='\t', quoting=csv.QUOTE_NONE)
        head = next(rows)
        at = {column: head.index(column) for column in ('name', 'module', 'typeUses', 'valueUses')}
        for row in rows:
            names[row[at['name']]] = len(module_of)
            module_of.append(int(row[at['module']]))
            uses.append([int(i) for column in ('typeUses', 'valueUses') if row[at[column]] != '-'
                         for i in row[at[column]].split()])
    missing = [name for name in mains if name not in names]
    if missing:
        fail(f'{export} has no constant {", ".join(missing)}')
    reached, stack = set(names[name] for name in mains), [names[name] for name in mains]
    while stack:
        for used in uses[stack.pop()]:
            if used not in reached:
                reached.add(used)
                stack.append(used)
    files = sorted({nodes[n][1] for n in kept})
    position = {file: n for n, file in enumerate(files)}
    file_of = {module: library_of(name) for module, name in modules.items()}
    table = collections.defaultdict(set)
    for constant in reached:
        source = position.get(file_of.get(module_of[constant]))
        if source is not None:
            for used in uses[constant]:
                target = position.get(file_of.get(module_of[used]))
                if target is not None and target != source:
                    table[source].add(target)
    out = ['# For each file with a declaration of closure.tsv, the files of this list, counted from 0, that',
           '# hold a constant which a constant of the file, reached from the main theorems, uses in its',
           '# statement or its proof. Written by scripts/informal_proofs.py --graph.',
           'file\tuses']
    out += [f'{file}\t{" ".join(map(str, sorted(table[n]))) or "-"}' for n, file in enumerate(files)]
    with open(os.path.join(folder, 'uses.tsv'), 'w', encoding='utf-8') as fh:
        fh.write('\n'.join(out) + '\n')
    print(f'{rel(folder)}: {len(kept)} declarations and {sum(nodes[n][3] for n in kept)} lines in '
          f'closure.tsv, {len(files)} files and {sum(len(v) for v in table.values())} uses in uses.tsv')


# --- the sources of a proof -------------------------------------------------------------------------

class Lean:
    """The Lean files of this repository and of the libraries, by the path that tooling/graph
    gives them (`Euler/Mean.lean`, `LeanPDE/PDE/...`)."""

    def __init__(self):
        self.files, self.unchecked = {}, 0

    def place(self, target, base):
        """(path of tooling/graph, address on GitHub) of the file that a link names, or None."""
        for label, _, _, address in LIBRARIES:
            for kind in ('blob', 'tree'):
                if target.startswith(f'{address}/{kind}/main/'):
                    return f'{label}/' + target[len(f'{address}/{kind}/main/'):], target
        if re.match(r'[a-z]+:', target):
            return None
        path = os.path.relpath(os.path.normpath(os.path.join(base, target)), ROOT)
        if path.startswith('..'):
            return None
        kind = 'tree' if os.path.isdir(os.path.join(ROOT, path)) else 'blob'
        return path.rstrip('/'), f'{GITHUB}/{kind}/main/{path.rstrip("/")}'

    def full(self, path):
        """The file on disk for a path of tooling/graph, or None when its library is not here."""
        for label, _, checkout, _ in LIBRARIES:
            if path.startswith(label + '/'):
                full = os.path.join(ROOT, checkout, path[len(label) + 1:])
                return full if os.path.isdir(os.path.join(ROOT, checkout)) else None
        return os.path.join(ROOT, path)

    def file(self, path):
        if path not in self.files:
            full = self.full(path)
            self.files[path] = LeanFile(full) if full and os.path.isfile(full) else None
        return self.files[path]


class Proof:
    """One folder of literature/informal: its sections, its lemmas and its closure, checked."""

    def __init__(self, name, lean, papers, relocate):
        self.name, self.folder = name, os.path.join(DATA, name)
        self.lean, self.papers, self.relocate = lean, papers, relocate
        self.errors, self.moves = [], []
        self.counts = collections.Counter()
        self.meta = self.load('proof.json')
        for key in ('title', 'subtitle', 'source'):
            if key not in self.meta:
                fail(f'{rel(self.folder)}/proof.json has no {key!r}')
        self.source = self.meta['source']
        for key in ('name', 'citation', 'pdf', 'sha256', 'pages', 'url'):
            if key not in self.source:
                fail(f'{rel(self.folder)}/proof.json: the source has no {key!r}')
        self.mains = read_roots(os.path.join(self.folder, 'roots.tsv'))
        if not self.mains:
            fail(f'{rel(self.folder)}/roots.tsv has no main theorem')
        self.closure = Closure(self.folder)
        if self.closure.note.get('theorems') != ', '.join(self.mains):
            fail(f'{rel(self.folder)}/closure.tsv is not the closure of the main theorems of roots.tsv; '
                 'run tooling/graph and --graph again')
        files = sorted(f for f in os.listdir(self.folder) if re.match(r'\d.*\.md$', f))
        if not files:
            fail(f'{rel(self.folder)} has no section NN-*.md')
        self.sections = [Section(self, n, f) for n, f in enumerate(files, 1)]
        self.by_file = {section.file: section for section in self.sections}
        self.lemmas = self.load('lemmas.json').get('lemmas', []) if \
            os.path.isfile(os.path.join(self.folder, 'lemmas.json')) else []
        self.lemma_number = {lemma.get('id'): n for n, lemma in enumerate(self.lemmas, 1)}
        self.outline = None

    def load(self, name):
        try:
            return json.loads(read(os.path.join(self.folder, name)))
        except ValueError as error:
            fail(f'{rel(self.folder)}/{name}: {error}')

    def error(self, where, message):
        self.errors.append(f'{where}: {message}')

    # -- the paper ------------------------------------------------------------------------------------

    def paper_outline(self):
        """The first page of every numbered section of the paper, read from the text layer: a
        chapter is a line `3. Title` or `Appendix A. Title` that the contents page has too, a
        section a line `3.4. Title`, each taken where it first comes in order. None without the PDF."""
        if self.outline is None:
            pages = [self.papers.lines(self.source['pdf'], self.source['sha256'], page)
                     for page in range(1, self.source['pages'] + 1)]
            if any(lines is None for lines in pages):
                self.outline = False
                return None
            seen = collections.Counter(squeeze(line) for lines in pages for line in lines
                                       if CHAPTER.match(line.strip()))
            starts, last = [], None                 # (label, page), in the order of the paper
            for page, lines in enumerate(pages, 1):
                for line in lines:
                    line = line.strip()
                    chapter, section = CHAPTER.match(line), HEADING.match(line)
                    if chapter and seen[squeeze(line)] > 1:
                        label = chapter.group(1) or chapter.group(2)
                        if page > 1 and label not in dict(starts):
                            starts.append((label, page))
                            last = (label, 0)
                    elif section and last and section.group(1) == last[0] and \
                            int(section.group(2)) == last[1] + 1:
                        starts.append((f'{section.group(1)}.{section.group(2)}', page))
                        last = (section.group(1), last[1] + 1)
            self.outline = {}
            for n, (label, page) in enumerate(starts):
                later = [p for other, p in starts[n + 1:] if '.' not in other or '.' in label]
                self.outline[label] = (page, later[0] if later else self.source['pages'])
        return self.outline or None

    def check_paper(self, where, words, page):
        """A link to the paper: the page of its words, and the labels they name."""
        found = PAGES.search(words)
        if not found:
            return self.error(where, f'the words {words!r} of a link to the paper do not end with '
                                     'their page, `p. 12` or `pp. 12–14`')
        first, last = int(found.group(1)), int(found.group(2) or found.group(1))
        if first != page:
            return self.error(where, f'{words!r} names page {first} and links to page {page}')
        if not 1 <= first <= last <= self.source['pages']:
            return self.error(where, f'{words!r}: the PDF has {self.source["pages"]} pages')
        self.counts['paper links'] += 1
        texts = [self.papers.text(self.source['pdf'], self.source['sha256'], p)
                 for p in range(first, last + 1)]
        if any(text is None for text in texts):
            self.counts['paper links without the PDF'] += 1
            return
        text, plain = ''.join(texts), re.sub(r'[*`$\\]', '', words)
        for label in EQUATION.findall(plain) + [' '.join(pair) for pair in NAMED.findall(plain)]:
            if squash(label) not in text:
                self.error(where, f'{label} is not on page{"s" if last > first else ""} '
                                  f'{first}{f" to {last}" if last > first else ""} of {self.source["pdf"]}.pdf')
        outline, named = self.paper_outline() or {}, SECTION.findall(plain)
        for label in named:
            if label not in outline:
                self.error(where, f'the text layer of {self.source["pdf"]}.pdf has no heading of §{label}')
        spans = [outline[label] for label in named if label in outline]
        if spans and not (min(a for a, _ in spans) <= first <= last <= max(b for _, b in spans)
                          and all(a <= last and first <= b for a, b in spans)):
            self.error(where, f'{words!r} names {first}{f" to {last}" if last > first else ""}, and '
                       + ', '.join(f'§{label} is on pages {outline[label][0]} to {outline[label][1]}'
                                   for label in named if label in outline))
        self.counts['paper links with their labels on their pages'] += 1

    # -- Lean -------------------------------------------------------------------------------------------

    def declaration(self, where, words, path, line, exact):
        """The full name of the declaration that a link names, at its line; None with an error.
        With --relocate a line that moved is followed, and the new line returned."""
        source = self.lean.file(path)
        if source is None:
            if self.lean.full(path) is None:
                self.lean.unchecked += 1
                return words, line
            return self.error(where, f'no file {path}')

        def named(name):
            return name == words or (not exact and name.endswith('.' + words))

        here = [name for name, (at, _) in source.declarations.items() if at == line and named(name)]
        if len(here) == 1:
            self.counts['Lean links'] += 1
            return here[0], line
        other = sorted((at, name) for name, (at, _) in source.declarations.items() if named(name))
        hint = f'it is declared on line {", ".join(str(at) for at, _ in other)}' if other else \
            f'the file declares no such name{"" if exact else " and no name that ends with it"}'
        if self.relocate and len(other) == 1:
            self.counts['Lean links'] += 1
            return other[0][1], other[0][0]
        return self.error(where, f'{words} is not declared at {path}:{line}; {hint}')

    def statement(self, path, name):
        """(line, kind, text, variable commands) of a declaration, cut from its file."""
        source = self.lean.file(path)
        line, text = source.statement(name)
        self.counts['statements cut from their files'] += 1
        return line, source.declarations[name][1], text, source.variables(name, text)

    # -- the coverage -------------------------------------------------------------------------------------

    def cover(self):
        """Assign the declarations of the closure to the sections: by the folders of the `**Code.**`
        paragraphs, and by the declarations of the `**Lean.**` paragraphs with what is behind them."""
        closure, rows = self.closure, self.closure.rows
        scopes = {}
        for section in self.sections:
            for path in section.scope:
                if path in scopes:
                    self.error(section.file, f'{path} is also in the Code paragraph of {scopes[path].file}')
                scopes[path] = section
        cache = {}

        def scope_of(file):
            if file not in cache:
                parts, found = file.split('/'), None
                for cut in range(len(parts), 0, -1):
                    found = scopes.get('/'.join(parts[:cut]))
                    if found:
                        break
                cache[file] = found
            return cache[file]

        for path, section in scopes.items():
            if not any(row[1] == path or row[1].startswith(path + '/') for row in rows):
                self.error(section.file, f'the closure has no declaration in {path}')
        self.described = collections.defaultdict(lambda: [0, 0])     # section number -> declarations, lines
        self.unscoped = collections.defaultdict(lambda: [0, 0])      # folder -> declarations, lines
        for name, file, _, lines, _ in rows:
            section = scope_of(file)
            tally = self.described[section.number] if section else \
                self.unscoped['/'.join(file.split('/')[:2 if file.count('/') > 1 else 1])]
            tally[0] += 1
            tally[1] += lines
        owner, alone = {}, set()
        for section in self.sections:
            for index, only in section.cited:
                if index in owner:
                    self.error(section.file, f'{rows[index][0]} is also in the Lean paragraph of '
                                             f'{owner[index].file}')
                owner[index] = section
                if only or rows[index][0] in self.mains:
                    alone.add(index)
        self.tied = collections.defaultdict(lambda: [0, 0, 0])       # section number -> cited, declarations, lines
        self.untied = []                                             # rows that no cited declaration covers
        for section in self.sections:
            self.tied[section.number][0] = len(section.cited)
        above = {}
        for index in reversed(closure.order):                       # from the main theorems down
            parent = rows[index][4]
            if index in owner:
                above[index] = index
            elif parent >= 0 and above.get(parent) is not None and above[parent] not in alone:
                above[index] = above[parent]
            else:
                above[index] = None
            if above[index] is None:
                self.untied.append(index)
            else:
                tally = self.tied[owner[above[index]].number]
                tally[1] += 1
                tally[2] += rows[index][3]
        self.above = above

    def uncovered(self, count):
        """The largest parts of the closure that no cited declaration covers: for each declaration
        that is not covered, the lines behind it that are not covered either."""
        rows, left = self.closure.rows, {}
        free = set(self.untied)
        for index in self.closure.order:                # from the leaves up
            if index in free:
                left[index] = left.get(index, 0) + rows[index][3]
                if rows[index][4] in free:
                    left[rows[index][4]] = left.get(rows[index][4], 0) + left[index]
        return sorted(left.items(), key=lambda item: -item[1])[:count]

    def steps(self):
        """The sections with a Code paragraph, and which of them use which: section A uses section B
        when a file of A uses a file of B. Returns (sections, set of pairs of section numbers)."""
        closure = self.closure
        scopes = {path: section for section in self.sections for path in section.scope}

        def scope_of(file):
            parts = file.split('/')
            for cut in range(len(parts), 0, -1):
                if '/'.join(parts[:cut]) in scopes:
                    return scopes['/'.join(parts[:cut])].number
            return None

        owner = [scope_of(file) for file in closure.files]
        self.step_uses = collections.Counter(
            (owner[n], owner[used]) for n, file in enumerate(closure.files) for used in closure.uses[file]
            if owner[n] and owner[used] and owner[n] != owner[used])
        pairs = set(self.step_uses)
        return [section for section in self.sections if section.scope], pairs


class Section:
    """One Markdown file of a proof: its links, checked, and its text for pandoc."""

    def __init__(self, proof, number, file):
        self.proof, self.number, self.file = proof, number, file
        self.path = os.path.join(proof.folder, file)
        self.text = read(self.path)
        found = re.match(r'# (.+?)\s*$', self.text.split('\n')[0])
        if not found:
            fail(f'{rel(self.path)} does not begin with a heading `# Title`')
        self.title = found.group(1)
        self.scope, self.cited, self.links = [], [], []

    def blocks(self):
        """The paragraphs of the file; a fenced code block or a display between `$$` is one."""
        out, current, fence = [], [], None
        for line in self.text.split('\n'):
            mark = re.match(r'\s*(```+|\$\$)', line)
            if fence:
                current.append(line)
                if mark and line.strip() == fence:
                    fence = None
            elif mark and line.strip().startswith(('```', '$$')) and \
                    not (line.strip().startswith('$$') and line.strip().endswith('$$') and len(line.strip()) > 2):
                current.append(line)
                fence = '$$' if line.strip().startswith('$$') else re.match(r'`+', line.strip()).group()
            elif line.strip():
                current.append(line)
            elif current:
                out.append('\n'.join(current))
                current = []
        if current:
            out.append('\n'.join(current))
        return out

    def check(self):
        """Check every link and collect what the Lean and Code paragraphs say."""
        proof = self.proof
        self.out = []
        for block in self.blocks():
            if block.lstrip().startswith(('```', '$$')):
                self.out.append(block)
                continue
            kind = next((k for k in FIXED if block.startswith(k)), None)
            self.out.append(proof.render(self, block, kind))
        return self

    def markdown(self):
        """The text of the section for pandoc, with the generated parts in place."""
        proof, out = self.proof, []
        for block in self.out:
            if block.strip() == '<!-- figure -->':
                out.append(proof.figure_markdown())
            elif block.strip() == '<!-- coverage -->':
                out.append(proof.coverage_markdown())
            elif block.startswith('**Code.**'):
                declarations, lines = proof.described[self.number]
                out.append(f'{block} In the closure: {number(declarations)} declarations, '
                           f'{number(lines)} lines.')
            else:
                out.append(block)
        out[0] = latex(f'\\FloatBarrier\\need{{{ROOM}}}') + f'\n\n# {self.title} {{#s{self.number}}}'
        return '\n\n'.join(out)


def render(proof, section, block, kind, where=None):
    """Check the links of a paragraph and return it as pandoc reads it. `section` is the section
    it is in, or None for a text of lemmas.json; `kind` is the fixed beginning of the paragraph."""
    where = where or section.file
    base = proof.folder
    statements = []

    def link(found):
        words, target, title = found.group(1), found.group(2), found.group(3)
        lean = LEAN_TARGET.match(target)
        if lean:
            place = proof.lean.place(lean.group(1), base)
            name = re.fullmatch(r'`([^`]+)`', words)
            if not place or not name:
                proof.error(where, f'a link to a Lean file has the name of a declaration in code as its '
                                   f'words, and a file of this repository or of a library: [{words}]({target})')
                return found.group()
            path, address = place
            line = int(lean.group(2))
            got = proof.declaration(where, name.group(1), path, line, exact=kind in FIXED[:2])
            if not got:
                return found.group()
            full, now = got
            if now != line:
                proof.moves.append((section.path if section else None, where, found.group(),
                                    found.group().replace(f'#L{line}', f'#L{now}'),
                                    f'{full} is at {path}:{now}, not at line {line}'))
                line = now
            index = proof.closure.find(path, full)
            if title not in (None, 'outside', 'alone'):
                proof.error(where, f'the title of the link to {full} is "outside", "alone" or nothing')
            if (index is None) != (title == 'outside') and proof.lean.file(path) is not None:
                proof.error(where, f'{full} ({path}:{line}) is '
                            + ('in the closure of the main theorems, and its link says "outside"'
                               if index is not None else
                               'not in closure.tsv: the main theorems do not use it (then the title '
                               'of its link is "outside"), or the closure is out of date'))
            elif index is not None and not 0 <= line - proof.closure.rows[index][2] < proof.closure.rows[index][3]:
                proof.error(where, f'closure.tsv has {full} on the {proof.closure.rows[index][3]} lines from '
                                   f'line {proof.closure.rows[index][2]} of {path}, and it is declared on line '
                                   f'{line}: run tooling/graph and --graph again')
            if section and kind == '**Lean.**' and index is not None:
                section.cited.append((index, title == 'alone'))
            elif title == 'alone':
                proof.error(where, f'the title "alone" is for a link of a Lean paragraph: {full}')
            url = f'{address}#L{line}'
            shown = f'[{code(name.group(1))}]({url})'
            if kind == '**Lean.**':
                return f'{shown} {where_macro(path, line)}'
            if kind == '**Lean statement.**':
                statements.append((full, path, line, url))
            return shown
        if kind == '**Code.**':
            place = proof.lean.place(target, base)
            if not place or not re.fullmatch(r'`[^`]+`', words):
                proof.error(where, f'a link of a Code paragraph names a folder or a file of this repository '
                                   f'or of a library, in code: [{words}]({target})')
                return found.group()
            path, address = place
            if proof.lean.full(path) is not None and not os.path.exists(proof.lean.full(path)):
                proof.error(where, f'no folder or file {path}')
            section.scope.append(path)
            return f'[{words}]({address})'
        if target.startswith(proof.source['url'] + '#page='):
            page = target[len(proof.source['url'] + '#page='):]
            if not page.isdigit():
                proof.error(where, f'the page of [{words}]({target}) is not a number')
            else:
                proof.check_paper(where, words, int(page))
            return found.group()
        if target in proof.by_file:
            other = proof.by_file[target]
            proof.counts['links between sections'] += 1
            return f'[Section {other.number}](#s{other.number})' if words == '§' else \
                f'{words} ([Section {other.number}](#s{other.number}))'
        if target.startswith('lemmas.json#'):
            ident = target[len('lemmas.json#'):]
            if ident not in proof.lemma_number:
                proof.error(where, f'lemmas.json has no lemma {ident!r}')
                return found.group()
            proof.counts['links to the appendix'] += 1
            label = f'[Statement A.{proof.lemma_number[ident]}](#{ident})'
            return label if words == '§' else f'{words} ({label})'
        if re.match(r'https?://', target):
            return found.group()
        proof.error(where, f'[{words}]({target}) is not a link to a Lean declaration, to the paper, to a '
                           'section, to a lemma or to a web page')
        return found.group()

    pieces = re.split(r'(\$\$.*?\$\$|\$[^$\n]*\$)', block, flags=re.S)       # no links inside formulas
    text = ''.join(piece if n % 2 else LINK.sub(link, piece) for n, piece in enumerate(pieces))
    if kind == '**Lean statement.**':
        out = []
        for full, path, line, url in statements:
            _, what, statement, binders = proof.statement(path, full)
            place = where_macro(path, line)
            if binders:
                lines = ' and '.join(str(at) for at, _ in binders)
                place += (f', after the `variable` command{"s" if len(binders) > 1 else ""} of line'
                          f'{"s" if len(binders) > 1 else ""} {lines}, in scope there')
            out += [latex('\\need{6\\baselineskip}'), '', f'**Lean.** [{code(full)}]({url}) {place}.', '',
                    '```'] + [command + '\n' for _, command in binders] + [statement, '```', '']
        if not statements:
            proof.error(where, 'a Lean statement paragraph has no link to a declaration')
        return '\n'.join(out).rstrip()
    return text


Proof.render = render


# --- the generated parts ----------------------------------------------------------------------------

def figure_dot(proof):
    """The figure of the steps for Graphviz: a box for each section with a Code paragraph, with the
    closure in its files, and the arrows of proof.json. An arrow `[A, B]` says that the step of
    section B uses the step of section A, and it must be backed by the closure: some file of B uses a
    file of A."""
    sections, pairs = proof.steps()
    counts = proof.step_uses
    out = ['digraph steps {', '  rankdir=TB; nodesep=0.25; ranksep=0.4; margin=0;',
           '  node [shape=box, style=rounded, fontname="DejaVu Sans", fontsize=9, margin="0.09,0.05"];',
           '  edge [arrowsize=0.6, color="#555555"];']
    arrows, linked = [], set()
    for pair in proof.meta.get('arrows', []):
        if len(pair) != 2 or any(file not in proof.by_file or not proof.by_file[file].scope for file in pair):
            proof.error('proof.json', f'an arrow joins two sections that have a Code paragraph: {pair}')
            continue
        first, second = (proof.by_file[file].number for file in pair)
        if not counts.get((second, first)):
            proof.error('proof.json', f'the arrow {pair}: no file of {pair[1]} uses a file of {pair[0]} '
                                      'in the closure')
        arrows.append((first, second))
        linked |= {first, second}
    for section in sections:
        declarations, lines = proof.described[section.number]
        title = section.title.replace('&', '&amp;').replace('<', '&lt;')
        rows, row = [], ''
        for word in title.split():                  # a title of more than 28 letters goes on two lines
            if row and len(row) + len(word) > 28:
                rows.append(row)
                row = word
            else:
                row = f'{row} {word}'.strip()
        rows.append(row)
        style = '' if section.number in linked else ', style="rounded,dashed"'
        cells = [f'<tr><td><b>{text}</b></td></tr>' for text in
                 [f'{section.number}. {rows[0]}'] + rows[1:]]
        cells.append(f'<tr><td><font point-size="7.5">{number(lines)} lines, {number(declarations)} '
                     'declarations</font></td></tr>')
        out.append(f'  s{section.number} [label=<<table border="0" cellborder="0" cellspacing="0" '
                   f'cellpadding="1">{"".join(cells)}</table>>{style}];')
    out += [f'  s{first} -> s{second};' for first, second in arrows]
    return '\n'.join(out + ['}', ''])


def figure_markdown(proof):
    loose = [section.number for section in proof.steps()[0]
             if not any(section.file in pair for pair in proof.meta.get('arrows', []))]
    note = (f' The dashed box{"es are" if len(loose) > 1 else " is"} used by every step.' if loose else '')
    theorems = 'main theorems' if len(proof.mains) > 1 else 'main theorem'
    return ('![The steps of the proof, each with the number of its section. An arrow goes from a step to '
            'a step that uses it. The arrows are the order of the argument as this text tells it, and the '
            'script checks each one against the closure: some declaration in the files of the second step '
            f'uses one in the files of the first.{note} The sizes are the lines and declarations of the '
            f'closure of the {theorems} in the files of the step, with docstrings, as measured on '
            f'{proof.closure.note.get("measured", "an unrecorded day")}.](figure.pdf)'
            '{width=100% height=78%}')


def coverage_markdown(proof):
    """The coverage tables: for each section the closure in its folders and behind its declarations;
    then the folders that no section describes; then the largest parts not behind a cited declaration."""
    closure = proof.closure
    total = closure.lines
    out = ['The numbers of this section, and the sizes in the figure of the steps and at the end of each '
           'Code paragraph, are read from a stored measurement, the file `closure.tsv` of this proof. '
           'They are not measured again when this text is built. '
           f'The closure was measured on {closure.note.get("measured", "an unrecorded day")}: '
           f'{number(len(closure.rows))} declarations and {number(total)} lines, in this repository, '
           'LeanPDE, SymLean and FloatLib. Mathlib and Lean are outside it. The build checks every '
           'declaration which this text names against the stored closure and against its line in the '
           'present sources. It does not check that the stored closure is still the closure of the main '
           f'theorem{"s" if len(proof.mains) > 1 else ""}; after a change of the Lean sources it has to be '
           'measured again.', '',
           latex('\\begingroup\\footnotesize'), '',
           '| Section | Declarations in its folders | Lines | Share | Declarations it names | Lines behind them | Share |',
           '|:-------------------------|-------:|-------:|------:|-------:|-------:|------:|']
    sums = [0, 0, 0, 0]
    for section in proof.sections:
        described, tied = proof.described.get(section.number, [0, 0]), proof.tied[section.number]
        if not described[1] and not tied[0]:
            continue
        sums = [sums[0] + described[0], sums[1] + described[1], sums[2] + tied[0], sums[3] + tied[2]]
        out.append(f'| {section.number}. {cell(section.title)} | {number(described[0])} | '
                   f'{number(described[1])} | {percent(described[1], total)} | {number(tied[0])} | '
                   f'{number(tied[2])} | {percent(tied[2], total)} |')
    out.append(f'| **All sections** | **{number(sums[0])}** | **{number(sums[1])}** | '
               f'**{percent(sums[1], total)}** | **{number(sums[2])}** | **{number(sums[3])}** | '
               f'**{percent(sums[3], total)}** |')
    left = len(closure.rows) - sums[0], total - sums[1]
    out.append(f'| In no folder of a section | {number(left[0])} | {number(left[1])} | '
               f'{percent(left[1], total)} | | {number(total - sums[3])} | {percent(total - sums[3], total)} |')
    out += ['', latex('\\endgroup'), '']
    if proof.unscoped:
        out += ['The declarations of the closure in no folder of a section, by folder:', '',
                latex('\\begingroup\\footnotesize'), '',
                '| Folder | Declarations | Lines | Share |', '|:-----------------------------|------:|------:|------:|']
        for folder, (declarations, lines) in sorted(proof.unscoped.items(), key=lambda item: -item[1][1]):
            out.append(f'| `{folder}` | {number(declarations)} | {number(lines)} | {percent(lines, total)} |')
        out += ['', latex('\\endgroup'), '']
    steps, _ = proof.steps()
    if steps:
        out += ['The files of the steps use each other as follows. An entry is the number of pairs of '
                'files, one of the section of the row and one of the section of the column, in which a '
                'declaration of the first uses a declaration of the second.', '',
                latex('\\begingroup\\footnotesize'), '',
                '| Uses | ' + ' | '.join(str(section.number) for section in steps) + ' |',
                '|:--|' + '--:|' * len(steps)]
        for row in steps:
            out.append(f'| **{row.number}** | ' + ' | '.join(
                '·' if row is column else number(proof.step_uses.get((row.number, column.number), 0)) or ''
                for column in steps) + ' |')
        out += ['', latex('\\endgroup'), '']
    return '\n'.join(out)


Proof.figure_markdown = figure_markdown
Proof.coverage_markdown = coverage_markdown


def appendix(proof):
    """The appendix, from lemmas.json: each lemma in words, its Lean statements cut from their
    files, and the table of its clauses. Checks the rows on the way."""
    if not proof.lemmas:
        return ''
    out = [latex(f'\\appendix\\need{{{ROOM}}}'), '', '# The key lemmas as Lean states them {#appendix}', '',
           'Each statement below is a lemma of the proof in words, then the Lean declarations that state '
           'it, cut from their files by the script, then a table that sets the clauses of the two side by '
           'side. In a row, the words are a literal part of the statement in words, which is the source of '
           'the row, and the Lean text is cut from the file and line shown. A grade is about the '
           'mathematics, not the notation:', '']
    out += [f'- **{grade}**: {meaning}' for grade, meaning in LEGEND if grade in GRADES]
    out += ['', 'Between two grades we take the less favourable one, and the reason says why. The script '
            'checks the quotes. It cannot check a grade.', '']
    seen = set()
    for n, lemma in enumerate(proof.lemmas, 1):
        where = f'lemmas.json, {lemma.get("id", f"lemma {n}")}'
        for key in ('id', 'title', 'statement', 'lean', 'rows', 'verdict'):
            if key not in lemma:
                fail(f'{rel(proof.folder)}/{where} has no {key!r}')
        if lemma['id'] in seen or not re.fullmatch(r'[a-z0-9-]+', lemma['id']):
            fail(f'{rel(proof.folder)}/{where}: an id is in small letters, digits and hyphens, and is used once')
        seen.add(lemma['id'])
        text = {key: proof.render(None, lemma[key], None, where) for key in ('statement', 'verdict')}
        out += [f'## {lemma["title"]} {{#{lemma["id"]}}}', '', f'**In words.** {text["statement"]}', '']
        if lemma.get('paper'):
            out += [f'**Paper.** {proof.render(None, lemma["paper"], None, where)}', '']
        for d, declaration in enumerate(lemma['lean']):
            path, name = declaration.get('file'), declaration.get('name')
            source = proof.lean.file(path) if path else None
            if source is None or name not in source.declarations:
                proof.error(where, f'{path} declares no {name}')
                continue
            line, kind, statement, binders = proof.statement(path, name)
            if line != declaration.get('line'):
                proof.moves.append((None, where, ('lemmas', n - 1, 'lean', d, 'line'), line,
                                    f'{name} is at {path}:{line}, not at line {declaration.get("line")}'))
                if not proof.relocate:
                    proof.error(where, f'{name} is at {path}:{line}, not at line {declaration.get("line")}')
            index = proof.closure.find(path, name)
            if (index is None) != bool(declaration.get('outside')):
                proof.error(where, f'{name} is {"" if index is not None else "not "}in the closure of the '
                                   f'main theorems, and its entry says {"" if index is None else "not "}so '
                                   '(`"outside": true`)')
            _, address = proof.lean.place(os.path.relpath(proof.lean.full(path), proof.folder), proof.folder) \
                if not path.startswith(tuple(label + '/' for label, _, _, _ in LIBRARIES)) else \
                (None, next(a for label, _, _, a in LIBRARIES if path.startswith(label + '/'))
                 + '/blob/main/' + path.split('/', 1)[1])
            place = where_macro(path, line)
            if binders:
                lines = ' and '.join(str(at) for at, _ in binders)
                place += (f', after the `variable` command{"s" if len(binders) > 1 else ""} of line'
                          f'{"s" if len(binders) > 1 else ""} {lines}, in scope there')
            if index is not None:
                place += f'; {number(proof.closure.behind[index])} lines of the closure are behind it'
            out += [latex('\\need{6\\baselineskip}'), '',
                    f'**Lean.** [{code(name)}]({address}#L{line}) {place}.', '',
                    '```'] + [command + '\n' for _, command in binders] + [statement, '```', '']
        out += [latex('\\begingroup\\footnotesize'), '', '| | In words | In Lean | Grade and reason |',
                '|--|-------------------------|------------------------------------|----------------------------|']
        for r, row in enumerate(lemma['rows'], 1):
            this = f'{where}, row {r}'
            for key in ('words', 'lean', 'grade', 'why'):
                if key not in row:
                    fail(f'{rel(proof.folder)}/{this} has no {key!r}')
            if row['grade'] not in GRADES:
                proof.error(this, f'the grade {row["grade"]!r} is not one of {", ".join(GRADES)}')
            if squeeze(row['words']) not in squeeze(lemma['statement']):
                proof.error(this, f'{squeeze(row["words"])[:60]!r} is not part of the statement in words')
            quotes = []
            for q, quote in enumerate(row['lean']):
                source = proof.lean.file(quote.get('file', ''))
                if source is None:
                    proof.error(this, f'no file {quote.get("file")}')
                    continue
                if not source.has_at(quote['line'], quote['text']):
                    found = source.find(quote['text'])
                    message = (f'the quote {squeeze(quote["text"])[:60]!r} does not start at '
                               f'{quote["file"]}:{quote["line"]}; ' +
                               (f'it starts on line {", ".join(map(str, found))}' if found else
                                'it is not in the file'))
                    if len(found) == 1:
                        proof.moves.append((None, this, ('lemmas', n - 1, 'rows', r - 1, 'lean', q, 'line'),
                                            found[0], message))
                    if not (proof.relocate and len(found) == 1):
                        proof.error(this, message)
                proof.counts['Lean quotes'] += 1
                quotes.append(f'{code(squeeze(quote["text"]))} {where_macro(quote["file"], quote["line"])}')
            if not quotes:
                proof.error(this, 'a row has a Lean quote')
            why = proof.render(None, row['why'], None, this)
            out.append(f'| {r} | {cell(row["words"])} | {f" {BREAK}".join(quotes)} | '
                       f'**{row["grade"]}.** {cell(why)} |')
        out += ['', latex('\\endgroup'), '']
        for note in lemma.get('notes', []):
            out += [proof.render(None, note, None, where), '']
        out += [f'**Verdict ({tally_words(lemma["rows"])}).** {text["verdict"]}', '']
    return '\n'.join(out)


def document(proof):
    """Check a proof and return the Markdown that pandoc reads."""
    for section in proof.sections:
        section.check()
    proof.cover()
    proof.dot = figure_dot(proof)
    tail = appendix(proof)
    if proof.relocate and proof.moves:
        return None
    if proof.errors:
        fail(f'{rel(proof.folder)}: {len(proof.errors)} failure{"s" if len(proof.errors) > 1 else ""}\n  '
             + '\n  '.join(proof.errors[:60]))
    front = [f'---\ntitle: "{proof.meta["title"]}"\nsubtitle: "{proof.meta["subtitle"]}"\n---', '']
    return '\n\n'.join(front + [section.markdown() for section in proof.sections] + [tail])


def write_moves(proof):
    """With --relocate: write the lines that moved into the section files and into lemmas.json."""
    data = None
    for path, where, old, new, message in proof.moves:
        if path:
            text = read(path)
            with open(path, 'w', encoding='utf-8') as fh:
                fh.write(text.replace(old, new))
        else:
            data = data or json.loads(read(os.path.join(proof.folder, 'lemmas.json')))
            holder = data
            for key in old[:-1]:
                holder = holder[key]
            holder[old[-1]] = new
        print(f'relocated: {where}: {message}')
    if data:
        with open(os.path.join(proof.folder, 'lemmas.json'), 'w', encoding='utf-8') as fh:
            json.dump(data, fh, indent=2, ensure_ascii=False)
            fh.write('\n')


def draw(dot):
    """The PDF of a figure, by Graphviz."""
    done = subprocess.run(['dot', '-Tpdf'], input=dot.encode('utf-8'), capture_output=True,
                          env=dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, TZ='UTC', LC_ALL='C.UTF-8'))
    if done.returncode:
        fail(f'dot failed: {done.stderr.decode(errors="replace").strip()}')
    return done.stdout


def stray_headings(raw, markdown, title):
    """The pages of a PDF whose last line is a heading of the text, as (page, line). A heading is
    known by its number and the words of its title up to the first formula. None without pdftotext."""
    if not shutil.which('pdftotext'):
        return None
    titles = {}                                 # the plain beginning of a title -> is it the whole title
    for line in markdown.split('\n'):
        found = re.match(r'#+ (.+?)(?: \{#[^}]*\})?\s*$', line)
        if found:
            plain = squeeze(re.split(r'[$`]', found.group(1))[0])
            titles[plain] = plain == squeeze(found.group(1))
    with tempfile.NamedTemporaryFile(suffix='.pdf') as fh:
        fh.write(raw)
        fh.flush()
        text = subprocess.run(['pdftotext', '-layout', fh.name, '-'], capture_output=True).stdout
    out = []
    for page, body in enumerate(text.decode('utf-8', 'replace').split('\f'), 1):
        lines = [squeeze(line) for line in body.split('\n') if line.strip()]
        lines = [line for line in lines if not line.isdigit() and title not in line]
        found = re.match(r'(?:\d+|[A-Z])(?:\.\d+)?\s+(.+)$', lines[-1]) if lines else None
        if found and any(found.group(1) == plain if whole else len(plain) > 3 and
                         found.group(1).startswith(plain) for plain, whole in titles.items()):
            out.append((page, lines[-1]))
    return out


def main():
    parser = argparse.ArgumentParser(description=' '.join(__doc__.split('\n\n')[0].split()))
    parser.add_argument('--check', action='store_true',
                        help='build in a temporary folder and compare with literature/informal')
    parser.add_argument('--data', action='store_true',
                        help='check the sources and stop, without pandoc, LuaLaTeX or dot')
    parser.add_argument('--relocate', action='store_true',
                        help='write the Lean lines that moved into the sources, and go on')
    parser.add_argument('--strict', action='store_true',
                        help='fail when the PDF of a paper or a checkout of a library is missing')
    parser.add_argument('--pdf-dir', action='append', default=[], metavar='DIR',
                        help='a folder with <pdf>.pdf of a paper, for the labels (may be repeated)')
    parser.add_argument('--keep', metavar='DIR', help='build in DIR and keep the LaTeX files and logs')
    parser.add_argument('--graph', action='append', default=[], metavar='NAME=REPORT',
                        help='write closure.tsv and uses.tsv of the proof NAME from a report of '
                             'tooling/graph made with its roots.tsv; needs --export')
    parser.add_argument('--export', metavar='DIR', help='the export that the reports of --graph were made from')
    parser.add_argument('--uncovered', type=int, metavar='N',
                        help='print the N largest parts of each closure that no cited declaration covers')
    args = parser.parse_args()
    if args.check and args.relocate:
        fail('--check writes nothing, so it does not go with --relocate')
    for pair in args.graph:
        name, _, report = pair.partition('=')
        if not args.export or not os.path.isfile(os.path.join(report, 'nodes.tsv')):
            fail('--graph NAME=REPORT needs a report with nodes.tsv, and --export with its export')
        write_closure(os.path.join(DATA, name), report, args.export)
    if args.graph:
        return 0

    names = sorted(name for name in os.listdir(DATA) if os.path.isfile(os.path.join(DATA, name, 'proof.json')))
    if not names:
        fail(f'no proof in {rel(DATA)}')
    lean = Lean()
    papers = Papers(args.pdf_dir + [os.path.join(ROOT, 'literature'), os.path.join(ROOT, '.lake', 'overlay-pdf')])
    proofs, texts = [], {}
    for name in names:
        proof = Proof(name, lean, papers, args.relocate)
        text = document(proof)
        if text is None:                            # --relocate found lines that moved
            write_moves(proof)
            proof = Proof(name, lean.__class__(), papers, False)
            text = document(proof)
        proofs.append(proof)
        texts[name] = text
        counts = proof.counts
        print(f'{name}: {len(proof.sections)} sections, {len(proof.lemmas)} lemmas with '
              f'{sum(len(lemma["rows"]) for lemma in proof.lemmas)} rows; {counts["Lean links"]} Lean links and '
              f'{counts["Lean quotes"]} Lean quotes at their lines, {counts["statements cut from their files"]} '
              f'statements cut from their files; {counts["paper links"]} links to the paper within its '
              f'{proof.source["pages"]} pages, {counts["paper links with their labels on their pages"]} with '
              'their labels on their pages')
        closure = proof.closure
        described = sum(tally[1] for tally in proof.described.values())
        tied = sum(tally[2] for tally in proof.tied.values())
        print(f'  closure: {number(len(closure.rows))} declarations, {number(closure.lines)} lines; '
              f'{percent(described, closure.lines)} of the lines in the folders of the sections, '
              f'{percent(tied, closure.lines)} behind the {sum(t[0] for t in proof.tied.values())} '
              'declarations they name')
        if counts['paper links without the PDF']:
            print(f'  not checked: the labels of {counts["paper links without the PDF"]} links to '
                  f'{proof.source["pdf"]}.pdf (not in a --pdf-dir, or no pdftotext)')
        if args.uncovered:
            for index, lines in proof.uncovered(args.uncovered):
                row = closure.rows[index]
                print(f'    {lines:>7,}  {row[0]}  ({row[1]}:{row[2]})')
    if lean.unchecked:
        print(f'  not checked: {lean.unchecked} links to a library that has no checkout here')
    if args.strict and (lean.unchecked or any(p.counts['paper links without the PDF'] for p in proofs)):
        fail('--strict: some links were not checked')
    if args.data:
        return 0

    setup = json.dumps(PAGE, sort_keys=True) + HEADER + PREAMBLE
    dots = {proof.name: proof.dot for proof in proofs}
    digests = {name: hashlib.sha256((texts[name] + dots[name] + setup).encode('utf-8')).hexdigest()
               for name in names}
    manifest_path = os.path.join(DATA, 'MANIFEST.json')
    recorded = json.loads(read(manifest_path)) if os.path.isfile(manifest_path) else None
    tools = Tools()
    have = tools.present() and bool(shutil.which('dot'))

    def versions():
        dot = subprocess.run(['dot', '-V'], capture_output=True, text=True)
        return dict(tools.versions(), dot=(dot.stderr or dot.stdout).strip())

    if args.check:
        if recorded is None:
            fail(f'no {rel(manifest_path)}; run the script without --check first')
        stale = [name for name in names if recorded['proofs'].get(name, {}).get('text_sha256') != digests[name]]
        stale += [name for name in recorded['proofs'] if name not in names]
        if stale:
            fail(f'stale: {", ".join(sorted(stale))}; {AGAIN}')
        for name in names:
            path = os.path.join(DATA, f'{name}.pdf')
            raw = open(path, 'rb').read() if os.path.isfile(path) else b''
            if hashlib.sha256(raw).hexdigest() != recorded['proofs'][name]['sha256']:
                fail(f'stale: {rel(path)} is not the PDF of MANIFEST.json; {AGAIN}')
        if not have:
            print('the text of every proof is current; no pandoc, lualatex or dot here, so no PDF was built')
            return 0
        if versions() != recorded['tools']:
            print(f'the text of every proof is current; the PDFs were built with '
                  f'{", ".join(recorded["tools"].values())}, and {", ".join(versions().values())} may write '
                  'other bytes, so they are not compared')
            return 0
    elif not have:
        fail('no pandoc (set PANDOC), no lualatex or no dot on PATH')

    folder = args.keep or tempfile.mkdtemp(prefix='informal-proofs-')
    if args.keep:
        shutil.rmtree(folder, ignore_errors=True)
        os.makedirs(folder)
    built = {}
    try:
        for proof in proofs:
            built[proof.name] = build(tools, folder, proof.name, proof.meta['title'], texts[proof.name],
                                      metadata=PAGE, header=PREAMBLE, options=['--number-sections'], runs=3,
                                      files={'figure.pdf': draw(dots[proof.name])})
    finally:
        if not args.keep:
            shutil.rmtree(folder, ignore_errors=True)
    for proof in proofs:
        stray = stray_headings(built[proof.name][0], texts[proof.name], proof.meta['title'])
        if stray:
            fail(f'{proof.name}: a heading is the last line of page '
                 + ', '.join(f'{page} ({line!r})' for page, line in stray))
    manifest = {'generator': 'scripts/informal_proofs.py', 'tools': versions(),
                'proofs': {name: {'file': f'{name}.pdf', 'pages': pages,
                                  'sha256': hashlib.sha256(raw).hexdigest(), 'text_sha256': digests[name]}
                           for name, (raw, pages) in built.items()}}
    if args.check:
        differ = [name for name, (raw, _) in built.items()
                  if open(os.path.join(DATA, f'{name}.pdf'), 'rb').read() != raw]
        if differ or manifest != recorded:
            fail(f'stale: {", ".join(sorted(differ)) or "MANIFEST.json"}; {AGAIN}')
        print(f'{len(built)} PDFs are current')
        return 0
    for name in (recorded or {}).get('proofs', {}):         # a proof of the last build that is gone
        if name not in built and os.path.isfile(os.path.join(DATA, f'{name}.pdf')):
            os.remove(os.path.join(DATA, f'{name}.pdf'))
    for name, (raw, pages) in built.items():
        with open(os.path.join(DATA, f'{name}.pdf'), 'wb') as fh:
            fh.write(raw)
        print(f'{rel(os.path.join(DATA, name + ".pdf"))}: {pages} pages, {len(raw)} bytes')
    with open(manifest_path, 'w', encoding='utf-8') as fh:
        json.dump(manifest, fh, indent=2)
        fh.write('\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
