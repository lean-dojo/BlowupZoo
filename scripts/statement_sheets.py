#!/usr/bin/env python3
"""Statement sheets: for each level of the ladder, a PDF that sets the source theorem against the
Lean theorem, clause by clause.

  python3 scripts/statement_sheets.py            write literature/sheets/ and docs/sheets/
  python3 scripts/statement_sheets.py --check    build in a temporary folder and compare
  python3 scripts/statement_sheets.py --data     check the data only, without pandoc or LuaLaTeX
  python3 scripts/statement_sheets.py --relocate follow the lines that moved, in the data, then go on

The input is literature/clauses/level-<n>.json, one file per level (literature/clauses/README.md
describes the format), literature/clauses/axioms.txt, and the Lean sources. A level holds one or
more comparisons. Each has the passages of the source it quotes, the Lean declarations it prints,
and a table with one row per clause: the words of the source, the Lean text that states them, a
grade and a reason. The output is literature/sheets/level-<n>.pdf, ladder-sheets.pdf with all
levels, and MANIFEST.json. docs/sheets/ gets a copy of the PDFs, for the site of the repository,
and index.html, a page with a line for each sheet; --check fails when the two folders differ.

Before it writes anything the script checks the data against the sources and stops at the first
failure:

* every Lean declaration it prints is cut from its file by name, at the line the data cites, with
  the `variable` commands in scope that bind a name it uses, and where the data names a second
  file with the declaration, usually the module that proves a theorem of a statement file, the two
  have the same text up to white space, the spelling of `fun x ↦` and the name prefixes the data
  lists;
* every Lean quote of a row occurs in its file, starting on the line the row cites;
* every line number that a reason, a note or a verdict names is in `cited` beside it, with its file
  and the text of the line, and the text starts on that line; every Lean file they name exists;
* the words of the source in a row are a literal part of a passage the comparison quotes;
* every passage is on the pages of its PDF: each run of words between two formulas or sentence
  marks is looked up in the text of the pages, in a PDF with the sha256 the data pins. Where the
  text layer of the PDF breaks a run, at a formula it sets out of line, the run is looked up in
  the pieces the layer keeps, and the script counts such runs;
* every theorem it prints has its line in axioms.txt, and the line names the three axioms only.

The script cannot check a formula of a passage against the PDF, and it cannot check a grade.

Quotes of LeanPDE are checked in a checkout of LeanPDE (--leanpde, default .lake/packages/LeanPDE)
and passages in <source>.pdf of a --pdf-dir (default literature/ and .lake/overlay-pdf). A checkout
or PDF that is missing is reported and its quotes are not checked; --strict makes that a failure.
The PDFs written do not depend on which of these checks ran.

It needs pandoc (the PANDOC variable, else pandoc on PATH), LuaLaTeX with the Latin Modern and
DejaVu fonts, and pdftotext for the passages. The build is reproducible, as in
book/tooling/ladder_pdf.py: fixed date and PDF ID. --check fails when a sheet is stale: when the
text that pandoc would read, with the settings of the page, differs from the one MANIFEST.json
records, or, with the tools of the manifest, when the PDF bytes differ. With other versions of
pandoc or LuaLaTeX only the text is compared, and the script says so. --keep DIR builds in DIR and
leaves the LaTeX files and logs there.

After a change to the Lean sources, --relocate writes the new line of every declaration, quote and
cited line into the level files, and the new numbers into the reasons and notes that name them,
where the text is still in its file at one place. It prints each change and stops at a text that
is gone or that is in the file twice. With --data it stops after that, without building.
"""
import argparse, glob, hashlib, html, json, os, re, shutil, subprocess, sys, tempfile, unicodedata

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(ROOT, 'literature', 'clauses')
OUT = os.path.join(ROOT, 'literature', 'sheets')
SITE = os.path.join(ROOT, 'docs', 'sheets')         # the copy that the site of the repository serves
REPO = 'BlowupZoo'                                  # this repository, in the data and on the sheets
GITHUB = 'https://github.com/Robertboy18/BlowupZoo'
EPOCH = '1767225600'        # 2026-01-01T00:00:00Z, so a PDF carries no time of its own
GRADES = ['Same', 'Same, different form', 'Better in Lean', 'Less in Lean', 'Not in the paper',
          'Not in Lean']
LEGEND = [
    ('Same', 'the Lean clause states the clause of the source.'),
    ('Same, different form', 'the two are equivalent, or the clause follows from the Lean clauses; '
                             'the row names the argument, in the library or on paper.'),
    ('Better in Lean', 'Lean assumes less or proves more in this clause, and the difference is '
                       'mathematical content.'),
    ('Less in Lean', 'Lean assumes more, or states a part or a special case of the clause. If the '
                     'library proves the rest elsewhere, the row says where.'),
    ('Not in the paper', 'a conclusion of the Lean theorem that the source theorem does not state.'),
    ('Not in Lean', 'a clause of the source theorem that the Lean theorem does not state.'),
]
# The rule for a clause that Lean states on a larger set than the source; literature/clauses/README.md
# has it with the other rules.
TOTAL = ('A Lean function has a value at every argument. A clause that is wider than in the source '
         'for that reason alone is Same, different form, and the row says so.')
# Lean notation that a reader of the papers may not know: a pattern to look for in the Lean text of
# a sheet, and how it reads. The legend of a sheet has the lines whose pattern occurs on it.
NOTATION = [
    (r'\bIcc\b', '`Icc a b` is $[a, b]$'),
    (r'\bIco\b', '`Ico a b` is $[a, b)$'),
    (r'\bIoc\b', '`Ioc a b` is $(a, b]$'),
    (r'\bIoo\b', '`Ioo a b` is $(a, b)$'),
    (r'\bIci\b', '`Ici a` is $[a, \\infty)$'),
    (r'\bIoi\b', '`Ioi a` is $(a, \\infty)$'),
    (r'\bIic\b', '`Iic a` is $(-\\infty, a]$'),
    (r'\bIio\b', '`Iio a` is $(-\\infty, a)$'),
    (r'×ˢ', '`s ×ˢ t` is the product of two sets, and `univ` is the whole space'),
    (r'\(\S+ · \S+\)|\(\S+ \S+ ·\)', '`(w · t)` is the function $x \\mapsto w(x, t)$, and `(w x ·)` is '
                                     '$t \\mapsto w(x, t)$'),
    (r'\bTendsto\b', '`Tendsto f l m` says that $f$ tends to $m$ along $l$'),
    (r'𝓝\[<\]', '`𝓝[<] T` is $t \\to T$ with $t < T$'),
    (r'𝓝\[>\]', '`𝓝[>] a` is $t \\to a$ with $t > a$'),
    (r'\batTop\b', '`atTop` is $+\\infty$'),
    (r'∀ᶠ \S+ in 𝓝\[<\]', '`∀ᶠ t in 𝓝[<] T` reads: for all $t < T$ close enough to $T$'),
    (r'∃ᶠ \S+ in 𝓝\[<\]', '`∃ᶠ t in 𝓝[<] T` reads: for some $t < T$ as close to $T$ as we like'),
    (r'⊤', '`⊤`, which is not the letter T, is $+\\infty$, so `< ⊤` says that a quantity is finite'),
    (r'ℝ≥0∞', '`ℝ≥0∞` is $[0, \\infty]$'),
    (r'∫⁻', '`∫⁻` is the lower Lebesgue integral, which is defined for every function and has its '
            'values in $[0, \\infty]$'),
    (r'⨆', '`⨆` is a supremum'),
    (r'=ᵐ\[', '`=ᵐ[μ]` is equality almost everywhere'),
    (r'∀ᵐ', '`∀ᵐ` reads: for almost every'),
]
AXIOMS = '[propext, Classical.choice, Quot.sound]'
AGAIN = 'run python3 scripts/statement_sheets.py'
WIDTHS = [2, 25, 38, 9, 26]         # of the columns of a clause table, in hundredths of the line
METADATA = {
    'documentclass': 'article',
    'fontsize': '10pt',
    'papersize': 'letter',
    'geometry': ['landscape', 'margin=1.4cm', 'footskip=0.7cm'],
    'colorlinks': True,
    'mainfont': 'Latin Modern Roman',
    'mainfontfallback': ['DejaVu Serif:mode=harf;', 'TeX Gyre DejaVu Math:mode=harf;'],
    'monofont': 'DejaVu Sans Mono',
    'monofontoptions': ['Scale=0.82'],
    'monofontfallback': ['DejaVu Sans:mode=harf;', 'TeX Gyre DejaVu Math:mode=harf;'],
    'mathfont': 'Latin Modern Math',
}
# Code may break after a dot, an underscore or a slash and before a capital inside a name, so that
# long Lean names and paths fit a column of a table.
# No font of TeX Live 2021 or of the DejaVu family has U+2B1D, the dot of Lean's `∇⬝`, so the
# header sets it as a reduced U+25AA and marks it as U+2B1D for copying and searching.
# A table that ends at the foot of a page runs over it by its last rule, about 3.4pt: longtable
# keeps no room for that rule. `\vfuzz` allows this much, 0.7cm above the page number.
HEADER = r"""```{=latex}
\tracinglostchars=2
\vfuzz=4pt
\usepackage{fvextra}
\RecustomVerbatimEnvironment{verbatim}{Verbatim}{breaklines,breakanywhere,fontsize=\small}
\pdfvariable trailerid {[<%s> <%s>]}
\usepackage{fancyhdr}
\pagestyle{fancy}\fancyhf{}\renewcommand{\headrulewidth}{0pt}
\fancyfoot[L]{\footnotesize %s}\fancyfoot[R]{\footnotesize\thepage}
\setlength{\parskip}{4pt plus 1pt}
\clubpenalty=10000 \widowpenalty=10000
\newcommand{\where}[1]{{\scriptsize\ttfamily\detokenize{#1}}}
\newcommand{\need}[1]{\par\begingroup\dimen0=\pagegoal\advance\dimen0-\pagetotal
  \ifdim\dimen0<#1\relax\ifdim\dimen0>0pt\vfil\break\fi\fi\endgroup}
\catcode"2B1D=\active
\makeatletter
\protected\def^^^^2b1d{\leavevmode\hbox to 0.602em{\hss
  \pdfextension literal direct{/Span <</ActualText <FEFF2B1D>>> BDC}%%
  \raise 0.16em\hbox{\fontsize{\dimexpr 0.55\dimexpr\f@size pt\relax\relax}{\f@baselineskip}%%
    \selectfont\char"25AA}%%
  \pdfextension literal direct{EMC}\hss}}
\makeatother
\directlua{
  local GLYPH, PENALTY, mono = node.id("glyph"), node.id("penalty"), {}
  local function is_mono(f)
    if mono[f] == nil then
      local data = font.getfont(f)
      mono[f] = data and string.find(tostring(data.fullname or data.name), "Mono") and true or false
    end
    return mono[f]
  end
  local function upper(c) return c >= 65 and c <= 90 end
  local function lower(c) return c >= 97 and c <= 122 end
  luatexbase.add_to_callback("pre_linebreak_filter", function(head)
    for n in node.traverse_id(GLYPH, head) do
      local m = n.next
      if m and m.id == GLYPH and is_mono(n.font) then
        local cost = nil
        if n.char == 46 or n.char == 95 or n.char == 47 then cost = 100
        elseif lower(n.char) and upper(m.char) then cost = 300 end
        if cost then
          local p = node.new(PENALTY)
          p.penalty = cost
          head = node.insert_after(head, n, p)
        end
      end
    end
    return head
  end, "sheets.codebreaks")
}
```
"""


def fail(message):
    """Stop with a message under the name of the script that was run (scripts/informal_proofs.py
    imports this module)."""
    sys.exit(f'{os.path.splitext(os.path.basename(sys.argv[0]))[0] or "statement_sheets"}: {message}')


def read(path):
    with open(path, encoding='utf-8') as fh:
        return fh.read()


def rel(path):
    return os.path.relpath(path, ROOT)


# --- Lean sources --------------------------------------------------------------------------------

DECLARATION = re.compile(
    r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public|nonrec)\s+)*'
    r'(theorem|lemma|def|abbrev|structure|class|inductive)\s+([^\s:({\[]+)')
SCOPE = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:public|noncomputable)\s+)*(namespace|section)\b\s*(\S*)')
BINDER = re.compile(r'[({\[⦃]([^:(){}\[\]⦃⦄]*):')        # the names of a binder with a type
NAME = r"(?!in\b)\w[\w']*"
BOUND = re.compile(rf'(?:[∀∃∑∏⨆λ]|∫⁻?|\bfun\b|\blet\b)\s*((?:{NAME}\s+)*{NAME})')    # `∀ x y`, `fun t`
OPENING, CLOSING = '([{⟨⦃', ')]}⟩⦄'


def squeeze(text):
    return ' '.join(text.split())


class LeanFile:
    """A Lean file, its lines, the full names of the declarations in it and its `variable`
    commands."""

    def __init__(self, path):
        self.path = path
        self.lines = read(path).split('\n')
        self.declarations = {}                  # full name -> (line number from 1, kind)
        self.commands = []                      # (line, text, scopes open there) of each `variable`
        self.open_at = {}                       # full name -> the scopes open at the declaration
        scopes, opened = [], []
        for number, line in enumerate(self.lines, 1):
            scope = SCOPE.match(line)
            if scope:
                scopes.append(scope.group(2) if scope.group(1) == 'namespace' else None)
                opened.append(number)
            elif re.match(r'end\b', line) and scopes:
                scopes.pop()
                opened.pop()
            if re.match(r'variable\b', line):
                self.commands.append((number, self.block(number), tuple(opened)))
            declaration = DECLARATION.match(line)
            if declaration:
                kind, name = declaration.groups()
                if name.startswith('_root_.'):
                    name = name[len('_root_.'):]
                else:
                    name = '.'.join([s for s in scopes if s] + [name])
                if name not in self.declarations:
                    self.declarations[name], self.open_at[name] = (number, kind), tuple(opened)

    def block(self, start):
        """A command that starts on a line, with the indented lines that continue it."""
        stop = start
        while stop < len(self.lines) and (not self.lines[stop].strip() or self.lines[stop][0].isspace()):
            stop += 1
        return '\n'.join(self.lines[start - 1:stop]).rstrip()

    def variables(self, name, text):
        """The `variable` commands in scope at a declaration that bind a name its text uses. Lean
        adds these binders to the declaration, so they are part of its statement. A name that the
        text binds itself, in a binder or after a quantifier, does not count: it hides the
        variable. The test reads the text and does not elaborate it."""
        start, scopes = self.declarations[name][0], self.open_at[name]
        own = {n for group in BINDER.findall(text) + BOUND.findall(text) for n in group.split()}
        found = []
        for line, command, opened in self.commands:
            names = [n for group in BINDER.findall(command) for n in group.split() if n not in own]
            if line < start and scopes[:len(opened)] == opened and any(
                    re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", text) for n in names):
                found.append((line, command))
        return found

    def statement(self, name):
        """The line and the text of a declaration: a theorem up to the `:=` that ends its
        statement, a definition or a structure whole."""
        if name not in self.declarations:
            fail(f'{rel(self.path)} declares no {name}')
        start, kind = self.declarations[name]
        if kind in ('theorem', 'lemma'):
            return start, self.signature(start)
        return start, self.block(start)

    def signature(self, start):
        text = '\n'.join(self.lines[start - 1:start + 199])
        depth, lets, i = 0, 0, 0
        while i < len(text):
            two = text[i:i + 2]
            if two == '--':
                i = text.find('\n', i) if '\n' in text[i:] else len(text)
            elif two == '/-':
                i = text.find('-/', i) + 2 if '-/' in text[i:] else len(text)
            elif text[i] in OPENING:
                depth, i = depth + 1, i + 1
            elif text[i] in CLOSING:
                depth, i = depth - 1, i + 1
            elif depth == 0 and re.match(r'(let|have)\s', text[i:]) and not text[i - 1].isalnum():
                lets, i = lets + 1, i + 3
            elif depth == 0 and two == ':=':
                if not lets:
                    return text[:i].rstrip()
                lets, i = lets - 1, i + 2
            elif depth == 0 and re.match(r'\swhere\s', text[i:]):
                return text[:i].rstrip()
            else:
                i += 1
        fail(f'{rel(self.path)}:{start}: no end of the statement in 200 lines')

    def has_at(self, line, quote):
        """Does the quote, up to white space, start on this line?"""
        if not 1 <= line <= len(self.lines):
            return False
        first = squeeze(self.lines[line - 1])
        tail = squeeze(' '.join(self.lines[line - 1:line + 59]))
        at = tail.find(squeeze(quote))
        return 0 <= at < len(first)             # so not on an empty line above the quote

    def find(self, quote):
        return [n for n in range(1, len(self.lines) + 1) if self.has_at(n, quote)]


class Sources:
    """The Lean files of this repository and of a LeanPDE checkout, and with --relocate the changes
    that bring the line numbers of the data up to date."""

    def __init__(self, leanpde, relocate=False):
        self.roots = {REPO: ROOT, 'LeanPDE': leanpde}
        self.files, self.checked, self.unchecked, self.cited = {}, 0, 0, 0
        self.relocate, self.moves, self.shifts = relocate, [], {}

    def available(self, repository):
        if repository not in self.roots:
            fail(f'no repository {repository!r}; the data may name {REPO} or LeanPDE')
        root = self.roots[repository]
        return bool(root) and os.path.isdir(root)

    def file(self, repository, path):
        key = (repository, path)
        if key not in self.files:
            full = os.path.join(self.roots[repository], path)
            if not os.path.isfile(full):
                fail(f'no file {path} in {repository}')
            self.files[key] = LeanFile(full)
        return self.files[key]

    def has(self, path):
        """Is this a file of the repository or of LeanPDE? Yes too when it may be one of a LeanPDE
        that is not here."""
        return any(os.path.isfile(os.path.join(root, path)) for root in self.roots.values() if root) \
            or not self.available('LeanPDE')

    def move(self, level, path, value, message):
        """A value of a level file that is out of date: a failure, and with --relocate a change of
        the file. `path` leads to the value in the file."""
        if not self.relocate:
            fail(message)
        self.moves.append((level['level'], path, value, message))

    def check_quote(self, quote, where, level, path):
        repository = quote.get('repo', REPO)
        if not self.available(repository):
            self.unchecked += 1
            return
        source = self.file(repository, quote['file'])
        if not source.has_at(quote['line'], quote['text']):
            found = source.find(quote['text'])
            hint = f'it starts on line {", ".join(map(str, found))}' if found else 'it is not in the file'
            message = (f'{where}: the quote {squeeze(quote["text"])[:70]!r} does not start at '
                       f'{quote["file"]}:{quote["line"]}; {hint}')
            # a text that is in the file twice: the place that moved as the last line before it did
            shifted = quote['line'] + self.shifts.get((repository, quote['file']), 0)
            if len(found) > 1 and shifted in found:
                found = [shifted]
            if len(found) != 1:
                fail(message)
            self.move(level, path + ['line'], found[0], message)
            self.shifts[repository, quote['file']] = found[0] - quote['line']
            quote['line'] = found[0]
        self.checked += 1

    def write_moves(self):
        """Write the changes of --relocate into the level files, which keep their form."""
        for number in sorted({move[0] for move in self.moves}):
            path = os.path.join(DATA, f'level-{number}.json')
            data = json.loads(read(path))
            for _, where, value, _ in (move for move in self.moves if move[0] == number):
                holder = data
                for key in where[:-1]:
                    holder = holder[key]
                holder[where[-1]] = value
            with open(path, 'w', encoding='utf-8') as fh:
                json.dump(data, fh, indent=2, ensure_ascii=False)
                fh.write('\n')
        for _, _, _, message in self.moves:
            print(f'relocated: {message}')


def same_statement(a, b, strip):
    def norm(text):
        text = text.replace('=>', '↦')
        for prefix in strip:
            text = text.replace(prefix, '')
        return ''.join(text.split())
    return norm(a) == norm(b)


# --- the PDFs of the sources ---------------------------------------------------------------------

QUOTES = str.maketrans({'‘': "'", '’': "'", '“': '"', '”': '"'})


def squash(text):
    """The letters of a text: no white space, no hyphens, ligatures and width forms undone, and
    straight quotation marks."""
    text = unicodedata.normalize('NFKC', text).translate(QUOTES)
    return ''.join(c for c in text if not c.isspace() and c not in '-‐‑')


class Papers:
    """The text of the pages of the source PDFs, read with pdftotext."""

    def __init__(self, directories):
        self.directories, self.paths, self.raw, self.pages = directories, {}, {}, {}
        self.checked, self.broken, self.missing = 0, 0, {}

    def path(self, name, sha256):
        """The PDF of a source, with the sha256 the data pins; None when it is in no folder or
        there is no pdftotext."""
        if (name, sha256) not in self.paths:
            path = next((p for p in (os.path.join(d, name + '.pdf') for d in self.directories)
                         if os.path.isfile(p)), None)
            if path and shutil.which('pdftotext'):
                with open(path, 'rb') as fh:
                    if hashlib.sha256(fh.read()).hexdigest() != sha256:
                        fail(f'{path} is not the PDF the data pins (sha256 {sha256})')
            self.paths[name, sha256] = path if shutil.which('pdftotext') else None
        return self.paths[name, sha256]

    def lines(self, name, sha256, page):
        """The lines of the text layer of a page, or None without the PDF."""
        key = (name, page)
        if key not in self.raw:
            path = self.path(name, sha256)
            if not path:
                return None
            done = subprocess.run(['pdftotext', '-f', str(page), '-l', str(page), path, '-'],
                                  capture_output=True)
            if done.returncode:
                fail(f'pdftotext failed on {path}: {done.stderr.decode(errors="replace").strip()}')
            self.raw[key] = done.stdout.decode('utf-8', errors='replace').split('\n')
        return self.raw[key]

    def text(self, name, sha256, page):
        key = (name, page)
        if key not in self.pages:
            lines = self.lines(name, sha256, page)
            if lines is None:
                return None
            # a line that is only a number is a page number
            self.pages[key] = squash(' '.join(l for l in lines if not l.strip().isdigit()))
        return self.pages[key]

    def check(self, passage, source, where):
        pages = passage['pages']
        texts = [self.text(source['pdf'], source['sha256'], page) for page in pages]
        if any(t is None for t in texts):
            self.missing[source['pdf']] = self.missing.get(source['pdf'], 0) + 1
            return
        text = ''.join(texts)
        for run in re.split(r'\$[^$]*\$|\[\.\.\.\]|[.:;](?:\s|$)', passage['quote']):
            words = [squash(w) for w in re.sub(r'[*`]', '', run).split()]
            if words:                   # the marks at the two ends belong to the formulas around
                words[0], words[-1] = words[0].lstrip('.,;:()'), words[-1].rstrip('.,;:()')
            words = [w for w in words if w]
            at = 0
            while at < len(words):      # the longest stretch of words that the page has in one piece
                stop = next((j for j in range(len(words), at, -1) if ''.join(words[at:j]) in text), None)
                if stop is None:
                    fail(f'{where}: the word {words[at]!r} of {" ".join(run.split())[:60]!r} is not on '
                         f'page {", ".join(map(str, pages))} of {source["pdf"]}.pdf')
                self.broken += at == 0 and stop < len(words)
                at = stop
        self.checked += 1


# --- the data ------------------------------------------------------------------------------------

def need(value, keys, where):
    for key in keys:
        if key not in value:
            fail(f'{where} has no {key!r}')


def load_axioms():
    """axioms.txt: the output of `#print axioms`, a list broken over lines joined."""
    lines = {}
    text = re.sub(r'\[propext,\s*Classical\.choice,\s*Quot\.sound\]', AXIOMS,
                  read(os.path.join(DATA, 'axioms.txt')))
    for line in text.split('\n'):
        found = re.match(r"'([^']+)' depends on axioms: (.*)$", line)
        if found:
            lines[found.group(1)] = line
    return lines


def load_levels():
    levels = []
    for path in sorted(glob.glob(os.path.join(DATA, 'level-*.json'))):
        where = rel(path)
        try:
            level = json.loads(read(path))
        except ValueError as error:
            fail(f'{where}: {error}')
        need(level, ['level', 'title', 'summary', 'equation', 'sources', 'scope', 'comparisons',
                     'verdict'], where)
        if os.path.basename(path) != f'level-{level["level"]}.json':
            fail(f'{where} holds level {level["level"]}')
        levels.append(level)
    if not levels:
        fail(f'no level-<n>.json in {rel(DATA)}')
    return sorted(levels, key=lambda l: l['level'])


# A line number in a reason, a note or a verdict: `path/File.lean:12` or `:12-15`, a `:20` after it
# for the same file, and "line 12", "lines 12 and 15", "lines 12 to 15" for the file that `cited` names.
REFERENCE = re.compile(r'(?P<file>(?:[\w-]+/)*[\w-]+\.lean)`?:(?P<a>\d+)(?:[-–](?P<b>\d+))?'
                       r'|`:(?P<c>\d+)(?:[-–](?P<d>\d+))?`'
                       r'|\blines? (?P<list>\d+(?:(?:, | and | to |[-–])\d+)*)')
LEAN_PATH = re.compile(r'(?<![\w/.-])((?:[\w-]+/)+[\w-]+\.lean)\b')


def named_lines(text):
    """(file or None, number, start, end) of each line number that a text names."""
    out, last = [], None
    for found in REFERENCE.finditer(text):
        if found.group('list'):
            at = found.start('list')
            out += [(None, int(n.group()), at + n.start(), at + n.end())
                    for n in re.finditer(r'\d+', found.group('list'))]
            continue
        if found.group('file'):
            last = found.group('file')
        out += [(last, int(found.group(g)), found.start(g), found.end(g))
                for g in (('a', 'b') if found.group('file') else ('c', 'd')) if found.group(g)]
    return out


def texts_of(holder, keys):
    """(path, text) of the texts of a level, a comparison or a row that may name lines."""
    for key in keys:
        value = holder.get(key, [])
        for path, text in [([key], value)] if isinstance(value, str) else \
                [([key, n], item) for n, item in enumerate(value)]:
            yield path, text


def check_cited(level, holder, path, keys, sources, where):
    """The line numbers that the texts of a level, a comparison or a row name. `cited` has the file
    and the text of each of these lines, and the text starts on the line, as for a quote of a row.
    With --relocate a line that moved is followed in `cited` and in the texts."""
    entries, texts = holder.get('cited', []), list(texts_of(holder, keys))
    names = [(file, number) for _, text in texts for file, number, _, _ in named_lines(text)]
    for _, text in texts:
        for file in LEAN_PATH.findall(text):
            if not sources.has(file):
                fail(f'{where}: the text names {file}, which is not a file of {REPO} or of LeanPDE')
    for entry in entries:
        need(entry, ['file', 'line', 'text'], f'{where}, cited')
        if not squeeze(entry['text']):
            fail(f'{where}: `cited` has no text for {entry["file"]}:{entry["line"]}')

    def meant(entry, file, number):
        return entry['line'] == number and (file is None or entry['file'].endswith(file))

    for file, number in names:
        if not any(meant(entry, file, number) for entry in entries):
            fail(f'{where}: the text names line {number}{" of " + file if file else ""}, and `cited` '
                 'does not have that line with its text')
    lines = []                                  # (file, the line in the data, the line now)
    for n, entry in enumerate(entries):
        if not any(meant(entry, file, number) for file, number in names):
            fail(f'{where}: `cited` has {entry["file"]}:{entry["line"]}, which the text does not name')
        old, quotes = entry['line'], sources.checked
        sources.check_quote(entry, f'{where}, cited', level, path + ['cited', n])
        sources.cited, sources.checked = sources.cited + sources.checked - quotes, quotes
        lines.append((entry['file'], old, entry['line']))
    if all(old == new for _, old, new in lines):
        return
    for where_to, text in texts:                # only with --relocate: the numbers in the texts
        out, at = [], 0
        for file, number, start, end in named_lines(text):
            new = {now for name, old, now in lines if old == number and (file is None or name.endswith(file))}
            if len(new) > 1:
                fail(f'{where}: the text names line {number} of two files, and one of them moved; '
                     'change the text and `cited` by hand')
            out += [text[at:start], str(new.pop())]
            at = end
        changed = ''.join(out) + text[at:]
        if changed != text:
            sources.move(level, path + where_to, changed, f'{where}: the line numbers in {where_to[0]!r}')
            target = holder if len(where_to) == 1 else holder[where_to[0]]
            target[where_to[-1]] = changed


def check_level(level, sources, papers, axioms):
    """Check a level against the sources and fill in what the sheet prints."""
    where = f'level {level["level"]}'
    for key, source in level['sources'].items():
        need(source, ['name', 'citation'], f'{where}, source {key}')
    check_cited(level, level, [], ['scope', 'verdict'], sources, where)
    for c, comparison in enumerate(level['comparisons']):
        here = f'{where}, {comparison.get("id", "?")}'
        there = ['comparisons', c]
        need(comparison, ['id', 'heading', 'passages', 'lean', 'rows', 'verdict'], here)
        check_cited(level, comparison, there, ['heading', 'verdict', 'notes'], sources, here)
        passages = {}
        for passage in comparison['passages']:
            need(passage, ['key', 'source', 'label', 'pages', 'quote'], f'{here}, a passage')
            if passage['source'] not in level['sources']:
                fail(f'{here}: passage {passage["key"]} names no source of the level')
            source = level['sources'][passage['source']]
            if 'pdf' in source:
                papers.check(passage, source, f'{here}, passage {passage["key"]}')
            passages[passage['key']] = passage
        for d, declaration in enumerate(comparison['lean']):
            need(declaration, ['name', 'file', 'line'], f'{here}, a Lean declaration')
            repository = declaration.get('repo', REPO)
            if repository != REPO:
                fail(f'{here}: {declaration["name"]} is printed from the sources, so it must be in '
                     'this repository')
            source = sources.file(repository, declaration['file'])
            line, text = source.statement(declaration['name'])
            if line != declaration['line']:
                sources.move(level, there + ['lean', d, 'line'], line,
                             f'{here}: {declaration["name"]} is at {declaration["file"]}:{line}, '
                             f'not at line {declaration["line"]}')
                sources.shifts[repository, declaration['file']] = line - declaration['line']
                declaration['line'] = line
            declaration['text'], declaration['kind'] = text, source.declarations[declaration['name']][1]
            declaration['variables'] = source.variables(declaration['name'], text)
            proved = declaration.get('proved')
            if proved:
                second = sources.file(repository, proved['file'])
                line, other = second.statement(declaration['name'])
                if line != proved['line']:
                    sources.move(level, there + ['lean', d, 'proved', 'line'], line,
                                 f'{here}: {declaration["name"]} is at {proved["file"]}:{line}, '
                                 f'not at line {proved["line"]}')
                    sources.shifts[repository, proved['file']] = line - proved['line']
                    proved['line'] = line
                binders = [[squeeze(command) for _, command in found] for found in
                           (declaration['variables'], second.variables(declaration['name'], other))]
                if not same_statement(text, other, proved.get('strip', [])) or binders[0] != binders[1]:
                    fail(f'{here}: {declaration["name"]} reads differently in '
                         f'{declaration["file"]} and {proved["file"]}')
            if declaration.get('axioms', False):
                if declaration['name'] not in axioms:
                    fail(f'{here}: no line for {declaration["name"]} in {rel(DATA)}/axioms.txt')
                if not axioms[declaration['name']].endswith(AXIOMS):
                    fail(f'{here}: {declaration["name"]} depends on other axioms')
                declaration['axioms_line'] = axioms[declaration['name']]
        for number, row in enumerate(comparison['rows'], 1):
            this = f'{here}, row {number}'
            need(row, ['grade', 'why'], this)
            if row['grade'] not in GRADES:
                fail(f'{this}: the grade {row["grade"]!r} is not one of {", ".join(GRADES)}')
            paper, lean = row.get('paper'), row.get('lean', [])
            if (paper is None) != (row['grade'] == 'Not in the paper'):
                fail(f'{this}: a row has no words of the source exactly when it is "Not in the paper"')
            if (not lean) != (row['grade'] == 'Not in Lean'):
                fail(f'{this}: a row has no Lean quote exactly when it is "Not in Lean"')
            if paper is None and row.get('also'):
                fail(f'{this}: a row with `also` has words of the source')
            for words in ([row] if paper is not None else []) + row.get('also', []):
                need(words, ['paper', 'from'], this)
                if words['from'] not in passages:
                    fail(f'{this}: no passage {words["from"]!r} in the comparison')
                if squeeze(words['paper']) not in squeeze(passages[words['from']]['quote']):
                    fail(f'{this}: {squeeze(words["paper"])[:60]!r} is not part of passage '
                         f'{words["from"]}')
            for q, quote in enumerate(lean):
                need(quote, ['text', 'file', 'line'], this)
                sources.check_quote(quote, this, level, there + ['rows', number - 1, 'lean', q])
            check_cited(level, row, there + ['rows', number - 1], ['why'], sources, this)


def tally(rows):
    return [(grade, sum(1 for r in rows if r['grade'] == grade)) for grade in GRADES
            if any(r['grade'] == grade for r in rows)]


def tally_words(rows):
    return '; '.join(f'{count} {grade}' for grade, count in tally(rows))


# --- the text that pandoc reads ------------------------------------------------------------------

def code(text):
    """Inline code in Markdown, whatever backquotes the text has."""
    fence = '`' * (max([len(run) for run in re.findall(r'`+', text)] or [0]) + 1)
    pad = ' ' if text.startswith('`') or text.endswith('`') else ''
    return f'{fence}{pad}{text}{pad}{fence}'


def latex(text):
    return f'`{text}`{{=latex}}'


def pages_words(pages):
    return f'page {pages[0]}' if len(pages) == 1 else f'pages {pages[0]} to {pages[-1]}'


def cell(text):
    """A cell of a pipe table is one line, and a bar outside code and formulas would end it."""
    parts = re.split(r'(`+.*?`+|\$[^$]*\$)', squeeze(text))
    return ''.join(part if n % 2 else part.replace('|', '\\|') for n, part in enumerate(parts))


# the label under the words of the source; its strut keeps it clear of the limits of a formula above
BREAK, SMALL, END = latex('\\newline{}'), latex('{\\scriptsize\\rule{0pt}{7.5pt}'), latex('}')


def table(comparison, main):
    passages = {p['key']: p for p in comparison['passages']}
    out = [latex('\\begingroup\\footnotesize'), '',
           '| | In the source | In Lean | Grade | Why |',
           '|' + '|'.join('-' * width for width in WIDTHS) + '|']
    for number, row in enumerate(comparison['rows'], 1):
        if row.get('paper') is None:
            paper = '(nothing)'
        else:
            parts = []
            for words in [row] + row.get('also', []):
                passage = passages[words['from']]
                short = passage.get('short', passage['label'])
                pages = passage['pages']
                where = f'p. {pages[0]}' if len(pages) == 1 else f'pp. {pages[0]} to {pages[-1]}'
                parts.append(f'{words["paper"]} {BREAK}{SMALL}{short}, {where}{END}')
            paper = f' {BREAK}'.join(parts)
        quotes = []
        for quote in row.get('lean', []):
            place = f'line {quote["line"]}' if (quote.get('repo', REPO), quote['file']) == main \
                else f'{quote["file"]}:{quote["line"]}'
            if quote.get('repo', REPO) != REPO:
                place = f'{quote["repo"]}, {place}'
            quotes.append(code(squeeze(quote['text'])) + ' ' + latex('\\where{' + place + '}'))
        lean = f' {BREAK}'.join(quotes) if quotes else '(nothing)'
        out.append(f'| {number} | {cell(paper)} | {lean} | **{row["grade"]}** | {cell(row["why"])} |')
    return out + ['', latex('\\endgroup'), '']


def need_lines(count):
    """Start a new page here unless this many lines are left on the page."""
    return latex(f'\\need{{{count}\\baselineskip}}')


# before a paragraph that is not to be divided between two pages; `\par\endgroup` ends it
WHOLE = latex('\\begingroup\\interlinepenalty=10000{}')


def sheet(level, combined=False):
    """The Markdown of one level."""
    title = f'Level {level["level"]}. {level["title"]}'
    rows = [row for comparison in level['comparisons'] for row in comparison['rows']]
    out = [f'# {title}', '', f'**Equation.** {level["equation"]}', '']
    citations = [source['citation'] for source in level['sources'].values()]
    if len(citations) == 1:
        out += [f'**Source.** {citations[0]}', '']
    else:
        out += ['**Sources.**', ''] + [f'- {citation}' for citation in citations] + ['']
    out += [f'**What the Lean theorem covers.** {level["scope"]}', '',
            f'**In one line.** {level["verdict"]} ({len(rows)} rows: {tally_words(rows)}.)', '']
    for comparison in level['comparisons']:
        out += [need_lines(8), '', f'## {comparison["heading"]}', '']
        for passage in comparison['passages']:
            name = level['sources'][passage['source']]['name']
            out += [need_lines(4), '',
                    f'**{passage["label"]}** ({name}, {pages_words(passage["pages"])}).', '']
            out += ['> ' + line for line in passage['quote'].split('\n')] + ['']
        for declaration in comparison['lean']:
            place = f'`{declaration["file"]}:{declaration["line"]}`'
            proved = declaration.get('proved')
            if proved and declaration['kind'] in ('theorem', 'lemma'):
                same = ('the same statement, up to the prefixes of names' if proved.get('strip')
                        else 'the same statement text')
                place += (f', a statement file. The library proves it at '
                          f'`{proved["file"]}:{proved["line"]}` with {same}')
            elif proved:
                place += (f', a statement file. The library has the same definition at '
                          f'`{proved["file"]}:{proved["line"]}`')
            binders = declaration['variables']
            if binders:
                lines = ' and '.join(str(line) for line, _ in binders)
                place += (f', after the `variable` command{"s" if len(binders) > 1 else ""} of line'
                          f'{"s" if len(binders) > 1 else ""} {lines}, in scope there')
            out += [need_lines(6), '',                         # the name stays with its statement
                    f'**Lean.** `{declaration["name"]}`, {place}.', '',
                    '```'] + [command + '\n' for _, command in binders] + [declaration['text'], '```', '']
            if 'axioms_line' in declaration:
                out += [f'Axioms: {code(declaration["axioms_line"])}', '']
        main = (REPO, comparison.get('main', comparison['lean'][0]['file']))
        out += [f'A line number without a file is a line of `{main[1]}`.', '']
        out += table(comparison, main)
        for note in comparison.get('notes', []):
            out += [note, '']
        out += [WHOLE + f'**Verdict ({tally_words(comparison["rows"])}).** {comparison["verdict"]}'
                + latex('\\par\\endgroup'), '']
    if not combined:
        out += legend([level])
    return '\n'.join(out)


def lean_text(levels):
    """All the Lean text that the sheets of these levels print."""
    return '\n'.join([declaration['text'] for level in levels for comparison in level['comparisons']
                      for declaration in comparison['lean']] +
                     [quote['text'] for level in levels for comparison in level['comparisons']
                      for row in comparison['rows'] for quote in row.get('lean', [])])


def legend(levels):
    text = lean_text(levels)
    notation = [re.sub(r'`[^`]*`', lambda code: code.group().replace(' ', '\u00a0'), reading)
                for pattern, reading in NOTATION if re.search(pattern, text)]
    together = latex('\\nopagebreak')
    # `\samepage` and the two `\nopagebreak` keep the legend on one page, with its heading
    out = ['## How to read a sheet', '', latex('\\begingroup\\samepage'), '',
           'A row sets words of the source against the Lean text that states them. The words are a '
           'literal part of a passage quoted on the sheet, and the Lean text is cut from the file and '
           'line shown. A grade is about the mathematics, not the notation:', '']
    out += [f'- **{grade}**: {meaning}' for grade, meaning in LEGEND]
    out += ['', together, '', TOTAL]
    if notation:
        out += ['', together, '', 'Lean notation: ' + '; '.join(notation) + '.']
    out += ['', together, '', 'The script `scripts/statement_sheets.py` builds the sheets from '
            '`literature/clauses/` and stops when a quote is not in its source.', '',
            latex('\\par\\endgroup'), '']
    return out


def span(levels):
    return f'levels {levels[0]["level"]} to {levels[-1]["level"]}'


def front(levels):
    out = [f'# Statement sheets, {span(levels)}', '',
           f'One sheet per level of the ladder of {REPO}. A sheet quotes the source theorem with '
           'its page, prints the Lean theorem from its file, and matches them clause by clause.', '']
    out += legend(levels)
    out += ['## The levels', '',
            '| Level | Source theorem | Lean theorem | Rows | In one line |',
            '|---|------------------|----------------------|-------------|--------------------------------|']
    for level in levels:
        rows = [row for comparison in level['comparisons'] for row in comparison['rows']]
        theorems = ', '.join(code(d['name']) for c in level['comparisons'] for d in c['lean']
                             if d.get('axioms', False))
        out.append(f'| {level["level"]} | {cell(level["summary"])} | {theorems} | '
                   f'{tally_words(rows)} | {cell(level["verdict"])} |')
    return '\n'.join(out + [''])


# --- the PDFs ------------------------------------------------------------------------------------

class Tools:
    def __init__(self):
        self.pandoc = os.environ.get('PANDOC') or shutil.which('pandoc')
        self.lualatex = shutil.which('lualatex')

    def versions(self):
        def first(tool):
            done = subprocess.run([tool, '--version'], capture_output=True, text=True)
            return done.stdout.split('\n')[0].replace('This is ', '').strip()
        return {'pandoc': first(self.pandoc), 'lualatex': first(self.lualatex)}

    def present(self):
        return bool(self.pandoc and self.lualatex)


def ruled(tex):
    """A thin rule between the rows of every table, which pandoc does not draw."""
    lines, body = tex.split('\n'), False
    for n, line in enumerate(lines):
        if line.startswith('\\endlastfoot'):
            body = True
        elif line.startswith('\\end{longtable}'):
            body = False
        elif body and line.endswith('\\\\') and not lines[n + 1].startswith('\\end{longtable}'):
            lines[n] = line + ' \\specialrule{0.15pt}{2pt}{2pt}'
    return '\n'.join(lines)


def build(tools, folder, name, title, markdown, metadata=METADATA, header='', options=(), runs=2,
          files=None):
    """Run pandoc and LuaLaTeX on the Markdown and return the bytes of the PDF and its pages.
    `metadata` is the look of the page, `header` more LaTeX for the preamble (a raw block, as
    HEADER), `options` more options of pandoc, and `files` the files that the text includes, by
    name, with their bytes. The defaults are those of a statement sheet."""
    work = os.path.join(folder, name)
    os.makedirs(work)
    digest = hashlib.md5(markdown.encode('utf-8'))
    for included, raw in sorted((files or {}).items()):
        digest.update(included.encode('utf-8') + raw)
        with open(os.path.join(work, included), 'wb') as fh:
            fh.write(raw)
    ident = digest.hexdigest().upper()
    metadata = dict(metadata, **{'title-meta': title, 'header-includes':
                                 HEADER % (ident, ident, f'{REPO}, {title}') + header})
    with open(os.path.join(work, f'{name}.md'), 'w', encoding='utf-8') as fh:
        fh.write(markdown)
    with open(os.path.join(work, 'metadata.json'), 'w', encoding='utf-8') as fh:
        json.dump(metadata, fh)
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE='1', TZ='UTC', LC_ALL='C.UTF-8')
    done = subprocess.run([tools.pandoc, f'{name}.md', '--from=markdown-smart', '--standalone',
                           '--metadata-file=metadata.json', '--columns=20', '--syntax-highlighting=none',
                           '--pdf-engine=lualatex', *options, '-o', f'{name}.tex'],
                          cwd=work, env=env, capture_output=True, text=True)
    if done.returncode:
        fail(f'pandoc failed on {name}: {done.stderr.strip()}')
    with open(os.path.join(work, f'{name}.tex'), encoding='utf-8') as fh:
        tex = ruled(fh.read())
    with open(os.path.join(work, f'{name}.tex'), 'w', encoding='utf-8') as fh:
        fh.write(tex)
    for _ in range(runs):           # the second run sets the widths of the tables and the bookmarks
        done = subprocess.run([tools.lualatex, '--interaction=nonstopmode', '--halt-on-error',
                               f'{name}.tex'], cwd=work, env=env, capture_output=True)
        if done.returncode:
            fail(f'lualatex failed; see {work}/{name}.log')
    log = read(os.path.join(work, f'{name}.log'))
    missing = sorted(set(re.findall(r'Missing character: There is no (.+?) \(', log)))
    if missing:
        fail(f'the fonts lack {", ".join(missing)}; see {work}/{name}.log')
    wide = re.findall(r'Overfull \\hbox \((\d+)\.\d+pt too wide\)', log)
    if any(int(points) > 12 for points in wide):
        fail(f'{name}: a line is {max(map(int, wide))}pt too wide; see {work}/{name}.log')
    tall = re.findall(r'Overfull \\vbox \((\d+)\.\d+pt too high\)', log)
    if tall:                            # more than the 4pt that the header allows
        fail(f'{name}: a page is {max(map(int, tall))}pt too high; see {work}/{name}.log')
    if 'Float too large for page' in log:
        fail(f'{name}: a figure with its caption is too tall for a page; see {work}/{name}.log')
    pages = re.search(r'Output written on .*?\((\d+) pages?', log, re.S)
    with open(os.path.join(work, f'{name}.pdf'), 'rb') as fh:
        return fh.read(), int(pages.group(1))


# --- the copy for the site -----------------------------------------------------------------------

# docs/sheets/index.html, in the form of docs/reproducibility.html: the style sheets of docs/assets
# and no script.
PAGE = """<!DOCTYPE html>

<html lang="en">
<head>
<meta charset="utf-8"/>
<meta content="width=device-width, initial-scale=1" name="viewport"/>
<meta content="Robert Joseph George" name="author"/>
<meta content="Statement sheets of %(repo)s: for each level of the blowup ladder, the source theorem set against the Lean theorem, clause by clause." name="description"/>
<title>Statement sheets · %(repo)s</title>
<link href="../assets/leanpde-favicon.png" rel="icon" type="image/png"/>
<link href="../assets/reader.css" rel="stylesheet"/>
<link href="../assets/reproducibility.css" rel="stylesheet"/>
</head>
<body>
<a class="skip" href="#record">Skip to the sheets</a>
<header class="masthead"><a class="project" href="../index.html"><img alt="LeanPDE" class="logo-light" height="318" src="../assets/leanpde-light.webp" width="1352"/></a><a class="record-return" href="../certified.html">What Lean certifies</a></header>
<main class="record-page" id="record" tabindex="-1"><article>
<h1>Statement sheets</h1>
<p>A sheet sets the theorem of one level of the ladder, as its source states it, against the Lean theorem, clause by clause. A row has words of the source with their page, the Lean text that states them with its file and line, a grade and a reason. The grades are Same; Same, different form; Better in Lean; Less in Lean; Not in the paper; Not in Lean.</p>
<p>For levels 0 to 3 and for the theorems of Alpöge and Buckmaster the source is our own ladder text, and those sheets say so. A script checks every quote against its Lean file or its PDF. It does not check the grades: whether a row is graded rightly is for a reader to judge.</p>
<p>All the sheets are also in one PDF, after a table of the levels: <a href="ladder-sheets.pdf">ladder-sheets.pdf</a> (%(pages)s pages, %(rows)s rows).</p>
<div aria-label="The statement sheets" class="table-scroll" role="region" tabindex="0"><table><thead><tr><th scope="col">Sheet</th><th scope="col">Source theorem</th><th scope="col">Lean theorem</th><th scope="col">Rows</th></tr></thead><tbody>
%(table)s
</tbody></table></div>
<p>The sheets are built by <a href="%(github)s/blob/main/scripts/statement_sheets.py"><code>scripts/statement_sheets.py</code></a> from the rows in <a href="%(github)s/tree/main/literature/clauses"><code>literature/clauses/</code></a>. The <a href="../overlay/index.html">annotated PDFs</a> show the ladder text and the paper of Hou, Wang and Yang with the Lean declarations that state their passages.</p>
</article></main>
</body>
</html>
"""
EXPONENT = {'p': 'ᵖ', '2': '²'}


def plain(text, where):
    """A title or a summary as plain text, for the page: a formula may hold letters, digits, a prime,
    an equals sign and an exponent that is `p` or 2."""
    def formula(found):
        out = re.sub(r'\^(.)', lambda power: EXPONENT.get(power.group(1), '^'), found.group(1))
        if not re.fullmatch(r"[A-Za-z0-9' =ᵖ²]+", out):
            fail(f'{where}: the page of docs/sheets cannot print the formula {found.group(0)}')
        return out.replace("'", '′')
    out = re.sub(r'\$([^$]*)\$', formula, text)
    if re.search(r'[$`*\\]', out):
        fail(f'{where}: the page of docs/sheets prints plain text, and {out!r} has markup')
    return html.escape(out)


def site_page(levels, manifest):
    """docs/sheets/index.html: a line for each sheet, with what it compares."""
    lines, total = [], 0
    for level in levels:
        where, name = f'level {level["level"]}', f'level-{level["level"]}'
        rows = [row for comparison in level['comparisons'] for row in comparison['rows']]
        total += len(rows)
        theorems = ', '.join(f'<code>{html.escape(d["name"])}</code>' for c in level['comparisons']
                             for d in c['lean'] if d.get('axioms', False))
        pages = manifest['sheets'][name]['pages']
        lines.append(f'<tr><td><a href="{name}.pdf">Level {level["level"]}</a>. '
                     f'{plain(level["title"], where)} ({pages} pages)</td>'
                     f'<td>{plain(level["summary"], where)}</td><td>{theorems}</td>'
                     f'<td>{len(rows)}: {html.escape(tally_words(rows))}</td></tr>')
    return PAGE % {'repo': REPO, 'github': GITHUB, 'table': '\n'.join(lines), 'rows': total,
                   'pages': manifest['sheets']['ladder-sheets']['pages']}


def site_stale(expected):
    """The names in docs/sheets/ that are missing, that differ from `expected` or that are not in it."""
    have = set(os.listdir(SITE)) if os.path.isdir(SITE) else set()
    return sorted(name for name in have | set(expected)
                  if name not in expected or name not in have
                  or not os.path.isfile(os.path.join(SITE, name))
                  or open(os.path.join(SITE, name), 'rb').read() != expected[name])


def main():
    parser = argparse.ArgumentParser(description=' '.join(__doc__.split('\n\n')[0].split()))
    parser.add_argument('--check', action='store_true',
                        help='build in a temporary folder and compare with literature/sheets')
    parser.add_argument('--leanpde', metavar='DIR',
                        default=os.path.join(ROOT, '.lake', 'packages', 'LeanPDE'),
                        help='a checkout of LeanPDE, for the quotes of LeanPDE')
    parser.add_argument('--pdf-dir', action='append', default=[], metavar='DIR',
                        help='a folder with <source>.pdf, for the passages (may be repeated)')
    parser.add_argument('--strict', action='store_true',
                        help='fail when a LeanPDE checkout or a source PDF is missing')
    parser.add_argument('--keep', metavar='DIR', help='build in DIR and keep the LaTeX files and logs')
    parser.add_argument('--data', action='store_true',
                        help='check the data against the sources and stop, without pandoc or LuaLaTeX')
    parser.add_argument('--relocate', action='store_true',
                        help='write the lines that moved into the level files, where their text is '
                             'still in its file at one place, and go on')
    args = parser.parse_args()
    if args.check and args.relocate:
        fail('--check writes nothing, so it does not go with --relocate')

    sources = Sources(args.leanpde, args.relocate)
    papers = Papers(args.pdf_dir + [os.path.join(ROOT, 'literature'),
                                    os.path.join(ROOT, '.lake', 'overlay-pdf')])
    axioms, levels = load_axioms(), load_levels()
    for level in levels:
        check_level(level, sources, papers, axioms)
    sources.write_moves()
    rows = sum(len(c['rows']) for l in levels for c in l['comparisons'])
    print(f'{len(levels)} levels, {rows} rows; {sources.checked} Lean quotes and {sources.cited} cited '
          f'lines at their lines, {papers.checked} passages on their pages')
    if papers.broken:
        print(f'  runs of words found in pieces, where the text layer of a PDF breaks them: '
              f'{papers.broken}')
    if sources.unchecked:
        print(f'  not checked: {sources.unchecked} quotes of LeanPDE (no checkout at {args.leanpde})')
    for name, count in sorted(papers.missing.items()):
        print(f'  not checked: {count} passages of {name}.pdf (not in a --pdf-dir, or no pdftotext)')
    if args.strict and (sources.unchecked or papers.missing):
        fail('--strict: some quotes were not checked')

    if args.data:
        return 0

    texts = {f'level-{level["level"]}': (f'statement sheet, level {level["level"]}', sheet(level))
             for level in levels}
    texts['ladder-sheets'] = (f'statement sheets, {span(levels)}', '\n\n\\newpage\n\n'.join(
        [front(levels)] + [sheet(level, combined=True) for level in levels]))
    setup = json.dumps(METADATA, sort_keys=True) + HEADER        # what else decides the look of a PDF
    digests = {name: hashlib.sha256((text + setup).encode('utf-8')).hexdigest()
               for name, (_, text) in texts.items()}

    manifest_path = os.path.join(OUT, 'MANIFEST.json')
    recorded = json.loads(read(manifest_path)) if os.path.isfile(manifest_path) else None
    tools = Tools()
    if args.check:
        if recorded is None:
            fail(f'no {rel(manifest_path)}; run the script without --check first')
        stale = [name for name in texts
                 if recorded['sheets'].get(name, {}).get('text_sha256') != digests[name]]
        stale += [name for name in recorded['sheets'] if name not in texts]
        if stale:
            fail(f'stale: {", ".join(sorted(stale))}; {AGAIN}')
        copies = {}                     # literature/sheets/ has the PDFs of the manifest, docs/sheets/ a copy
        for name in texts:
            path = os.path.join(OUT, f'{name}.pdf')
            copies[f'{name}.pdf'] = open(path, 'rb').read() if os.path.isfile(path) else b''
            if hashlib.sha256(copies[f'{name}.pdf']).hexdigest() != recorded['sheets'][name]['sha256']:
                fail(f'stale: {rel(path)} is not the PDF of MANIFEST.json; {AGAIN}')
        copies['index.html'] = site_page(levels, recorded).encode('utf-8')
        if site_stale(copies):
            fail(f'stale: {", ".join(rel(os.path.join(SITE, name)) for name in site_stale(copies))}; '
                 f'{AGAIN}')
        if not tools.present():
            print('the text of every sheet is current; no pandoc or lualatex here, so no PDF was built')
            return 0
        if tools.versions() != recorded['tools']:
            print(f'the text of every sheet is current; the PDFs were built with '
                  f'{recorded["tools"]["pandoc"]} and {recorded["tools"]["lualatex"]}, and '
                  f'{" and ".join(tools.versions().values())} may write other bytes, so they are '
                  'not compared')
            return 0
    elif not tools.present():
        fail('no pandoc (set PANDOC) or no lualatex on PATH')

    folder = args.keep or tempfile.mkdtemp(prefix='statement-sheets-')
    if args.keep:
        shutil.rmtree(folder, ignore_errors=True)
        os.makedirs(folder)
    built = {}
    try:
        for name, (title, text) in texts.items():
            built[name] = build(tools, folder, name, title, text)
    finally:
        if not args.keep:
            shutil.rmtree(folder, ignore_errors=True)
    manifest = {'generator': 'scripts/statement_sheets.py', 'tools': tools.versions(),
                'sheets': {name: {'file': f'{name}.pdf', 'pages': pages,
                                  'sha256': hashlib.sha256(raw).hexdigest(), 'text_sha256': digests[name]}
                           for name, (raw, pages) in built.items()}}
    if args.check:
        differ = [name for name, (raw, _) in built.items()
                  if not os.path.isfile(os.path.join(OUT, f'{name}.pdf'))
                  or open(os.path.join(OUT, f'{name}.pdf'), 'rb').read() != raw]
        if differ or manifest != recorded:
            fail(f'stale: {", ".join(sorted(differ)) or "MANIFEST.json"}; {AGAIN}')
        print(f'{len(built)} PDFs are current, and {rel(SITE)} has a copy of them and its page')
        return 0
    os.makedirs(OUT, exist_ok=True)
    for name in (recorded or {}).get('sheets', {}):     # a sheet of the last build that is gone
        if name not in built and os.path.isfile(os.path.join(OUT, f'{name}.pdf')):
            os.remove(os.path.join(OUT, f'{name}.pdf'))
    for name, (raw, pages) in built.items():
        with open(os.path.join(OUT, f'{name}.pdf'), 'wb') as fh:
            fh.write(raw)
        print(f'{rel(os.path.join(OUT, name + ".pdf"))}: {pages} pages, {len(raw)} bytes')
    with open(manifest_path, 'w', encoding='utf-8') as fh:
        json.dump(manifest, fh, indent=2)
        fh.write('\n')
    copies = {f'{name}.pdf': raw for name, (raw, _) in built.items()}
    copies['index.html'] = site_page(levels, manifest).encode('utf-8')
    os.makedirs(SITE, exist_ok=True)
    for name in site_stale(copies):                     # only the PDFs and the page are in docs/sheets/
        if name in copies:
            with open(os.path.join(SITE, name), 'wb') as fh:
                fh.write(copies[name])
        else:
            os.remove(os.path.join(SITE, name))
    print(f'{rel(SITE)}: a copy of the {len(built)} PDFs, and index.html')
    return 0


if __name__ == '__main__':
    sys.exit(main())
