#!/usr/bin/env python3
"""The PDF of the blowup ladder: one document of our own text that states every level, 0 to 8.

It joins three texts in this order: the section "What it covers" of the top README, which states
the theorem of each level and gives the De Gregorio statement; chapter 34, which proves levels 0 to
3.5 and 4.5; and chapter 1, which states the theorems of levels 5 to 7. The book leaves out levels
4 and 8, so the README is where we state them. literature/fluid-blowup-ladder.jsonl links the
passages of this PDF to the Lean, and the PDF overlay shows them.

  python3 book/tooling/ladder_pdf.py [--out PATH]

writes .lake/overlay-pdf/fluid-blowup-ladder.pdf, where pdf-overlay/tools/serve.py looks for the
PDF of that source, and prints its sha256, size and pages. It needs pandoc (the PANDOC variable,
else pandoc on PATH) and LuaLaTeX with the Latin Modern and DejaVu fonts, and builds in
.lake/ladder-pdf/. The build is reproducible: the date is fixed, and so is the PDF's ID, so the same
pandoc and TeX Live give the same bytes wherever the checkout is. It exits 1 when the PDF is not
the one the records pin.

For the PDF, `[[Name]]` becomes `Name` in code, `{{cNN.key}}` the glossary label, a citation its
number in the list of references, a link inside the book or the repository its text, a `::: plain`
block a quotation, and an animation its PNG frame.
"""
import argparse, glob, hashlib, json, os, re, shutil, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BOOK = os.path.join(ROOT, 'book', 'content')
NAME = 'fluid-blowup-ladder'
CHAPTERS = ['34-the-blowup-ladder.md', '01-what-is-proved.md']
README_START, README_END = '## What it covers', 'The other theorems are in the statement files'
EPOCH = '1767225600'        # 2026-01-01T00:00:00Z, so the PDF carries no time of its own
PINNED_WITH = 'pandoc 3.9 and LuaHBTeX 1.13.0 (TeX Live 2021)'   # what made the PDF the records pin
METADATA = {
    'title': 'The blowup ladder, levels 0 to 8',
    'subtitle': 'From the README and the book of BlowupZoo',
    'documentclass': 'article',
    'fontsize': '10pt',
    'geometry': 'margin=2.2cm',
    'toc': True,
    'toc-depth': 2,
    'colorlinks': True,
    'mainfont': 'Latin Modern Roman',
    'mainfontfallback': ['DejaVu Serif:mode=harf;', 'TeX Gyre DejaVu Math:mode=harf;'],
    'monofont': 'DejaVu Sans Mono',
    'monofontoptions': ['Scale=0.85'],
    'monofontfallback': ['DejaVu Sans:mode=harf;', 'TeX Gyre DejaVu Math:mode=harf;'],
    'mathfont': 'Latin Modern Math',
}
# Lean names in code may break after a dot, an underscore or a slash, so that long names fit a line.
HEADER = r"""```{=latex}
\tracinglostchars=2
\usepackage{fvextra}
\RecustomVerbatimEnvironment{verbatim}{Verbatim}{breaklines,breakanywhere}
\pdfvariable trailerid {[<%s> <%s>]}
\makeatletter\define@key{Gin}{alt}{}\makeatother
\directlua{
  local GLYPH, PENALTY, mono = node.id("glyph"), node.id("penalty"), {}
  local function is_mono(f)
    if mono[f] == nil then
      local data = font.getfont(f)
      mono[f] = data and string.find(tostring(data.fullname or data.name), "Mono") and true or false
    end
    return mono[f]
  end
  luatexbase.add_to_callback("pre_linebreak_filter", function(head)
    for n in node.traverse_id(GLYPH, head) do
      if (n.char == 46 or n.char == 95 or n.char == 47) and is_mono(n.font) and n.next and n.next.id == GLYPH then
        local p = node.new(PENALTY)
        p.penalty = 100
        head = node.insert_after(head, n, p)
      end
    end
    return head
  end, "ladder.codebreaks")
}
```
"""
# The CommonMark reader gives a table no column widths, so a table too wide for the page gets widths
# in proportion to its longest cells, and its cells wrap. A column keeps room for its longest piece
# that cannot break: a word of the text, or the part of a code name between two of its break points
# (see HEADER). CODE and TEXT are the share of the room of four columns that one character takes,
# about 5.2pt and 4.8pt of 451pt.
WIDTHS = """
local CODE, TEXT = 0.012, 0.0107

function Table(tbl)
  local widths, floors, total = {}, {}, 0
  local function measure(rows)
    for _, row in ipairs(rows) do
      for i, cell in ipairs(row.cells) do
        local n = utf8.len(pandoc.utils.stringify(cell.contents)) or 0
        widths[i] = math.max(widths[i] or 7, math.min(n, 60))
        pandoc.walk_block(pandoc.Div(cell.contents), {
          Code = function(el)
            for piece in el.text:gmatch("[^._/]*[._/]?") do
              floors[i] = math.max(floors[i] or 0, (utf8.len(piece) or 0) * CODE)
            end
          end,
          Str = function(el)
            floors[i] = math.max(floors[i] or 0, (utf8.len(el.text) or 0) * TEXT)
          end,
        })
      end
    end
  end
  measure(tbl.head.rows)
  for _, body in ipairs(tbl.bodies) do measure(body.body) end
  for _, w in ipairs(widths) do total = total + w end
  if total <= 90 then return nil end
  local share, lack, spare = {}, 0, 0
  for i, w in ipairs(widths) do
    share[i] = w / total
    local floor = floors[i] or 0
    if share[i] < floor then lack = lack + floor - share[i] else spare = spare + share[i] - floor end
  end
  if lack > 0 and lack <= spare then      -- the others give up room in proportion to their spare room
    for i in ipairs(widths) do
      local floor = floors[i] or 0
      if share[i] < floor then
        share[i] = floor
      else
        share[i] = share[i] - lack * (share[i] - floor) / spare
      end
    end
  end
  for i, spec in ipairs(tbl.colspecs) do tbl.colspecs[i] = {spec[1], share[i]} end
  return tbl
end
"""


def fail(message):
    sys.exit(f'ladder_pdf: {message}')


def read(path):
    with open(path, encoding='utf-8') as fh:
        return fh.read()


def readme_section():
    text = read(os.path.join(ROOT, 'README.md'))
    start, end = text.find(README_START + '\n'), text.find(README_END)
    if start < 0 or end < start:
        fail(f'README.md has no section from {README_START!r} to {README_END!r}')
    return text[start + 1:end].rstrip() + '\n'             # a section of its own, like a chapter


def chapter(name):
    text = read(os.path.join(BOOK, 'chapters', name))
    head = re.match(r'---\n(.*?)\n---\n', text, re.S)
    title = re.search(r'^title: (.+)$', head.group(1), re.M) if head else None
    if not title:
        fail(f'{name} has no title in its front matter')
    return f'# {title.group(1)}\n' + text[head.end():]


class Text:
    """The book's own markup, rewritten for pandoc."""

    def __init__(self):
        self.glossary = {}
        for path in sorted(glob.glob(os.path.join(BOOK, 'glossary', '*.json'))):
            self.glossary.update({k: v['label'] for k, v in json.loads(read(path)).items()})
        self.references = {r['key']: r for r in json.loads(read(os.path.join(BOOK, 'references.json')))}
        self.cited, self.figures = [], []

    def cite(self, match):
        numbers = []
        for key in re.findall(r'@([\w:.-]+)', match.group(0)):
            if key not in self.references:
                fail(f'no reference {key!r} in book/content/references.json')
            if key not in self.cited:
                self.cited.append(key)
            numbers.append(str(self.cited.index(key) + 1))
        return '[' + ', '.join(numbers) + ']'

    def figure(self, match):
        alt, path, caption = match.groups()
        if path.endswith('.gif'):
            path = path[:-4] + '.png'
        if not os.path.isfile(os.path.join(BOOK, path)):
            fail(f'no figure book/content/{path}')
        self.figures.append(path)
        return f'![{caption or alt}]({path})'

    def rewrite(self, text):
        text = re.sub(r'\[\[([^\]|]+)\]\]', r'`\1`', text)
        text = re.sub(r'\{\{(c\d\d\.[a-z0-9_.-]+)\}\}',
                      lambda m: self.glossary.get(m.group(1)) or fail(f'no glossary entry {m.group(1)}'), text)
        text = re.sub(r'\[@[^\]]*\]', self.cite, text)
        text = re.sub(r'!\[([^\]]*)\]\(([^ )]+)(?: "((?:[^"\\]|\\.)*)")?\)', self.figure, text)
        text = re.sub(r'(?<!!)\[([^\]\n$]+)\]\((?:#[^)\s]*|[A-Za-z][\w./-]*)\)', r'\1', text)
        out, plain = [], False
        for line in text.split('\n'):
            if line.strip() == '::: plain':
                plain = True
            elif plain and line.strip() == ':::':
                plain = False
            else:
                out.append('> ' + line if plain else line)
        return '\n'.join(out)

    def reference_list(self):
        rows = ['# References', '']
        for n, key in enumerate(self.cited, 1):
            r = self.references[key]
            parts = [r.get('authors'), f'*{r["title"]}*' if r.get('title') else None, r.get('venue')]
            if r.get('year') and r['year'] not in (r.get('venue') or ''):
                parts.append(r['year'])
            row = f'{n}. ' + ', '.join(p for p in parts if p) + '.'
            if r.get('url'):
                row += f' <{r["url"]}>'
            rows.append(row)
        return '\n'.join(rows) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--out', default=os.path.join(ROOT, '.lake', 'overlay-pdf', f'{NAME}.pdf'))
    args = parser.parse_args()
    pandoc = os.environ.get('PANDOC') or shutil.which('pandoc') or fail('no pandoc: set PANDOC')
    lualatex = shutil.which('lualatex') or fail('no lualatex on PATH')

    text = Text()
    markdown = '\n\n'.join(text.rewrite(part) for part in [readme_section(), *map(chapter, CHAPTERS)])
    markdown += '\n\n' + text.reference_list()
    build = os.path.join(ROOT, '.lake', 'ladder-pdf')
    shutil.rmtree(build, ignore_errors=True)
    os.makedirs(build)
    for path in text.figures:      # copied, so that nothing in the build names where the checkout is
        os.makedirs(os.path.dirname(os.path.join(build, path)), exist_ok=True)
        shutil.copyfile(os.path.join(BOOK, path), os.path.join(build, path))
    ident = hashlib.md5(markdown.encode('utf-8')).hexdigest().upper()
    metadata = dict(METADATA, **{'header-includes': HEADER % (ident, ident)})
    with open(os.path.join(build, f'{NAME}.md'), 'w', encoding='utf-8') as fh:
        fh.write(markdown)
    with open(os.path.join(build, 'metadata.json'), 'w', encoding='utf-8') as fh:
        json.dump(metadata, fh)
    with open(os.path.join(build, 'widths.lua'), 'w', encoding='utf-8') as fh:
        fh.write(WIDTHS)
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE='1', TZ='UTC', LC_ALL='C.UTF-8')
    # CommonMark, as GitHub and the reader read the sources, so that `T*, and ... T*` is no emphasis
    subprocess.run([pandoc, f'{NAME}.md', '--from=commonmark_x+implicit_figures-smart-subscript-superscript',
                    '--standalone', '--metadata-file=metadata.json', '--lua-filter=widths.lua',
                    '--syntax-highlighting=none', '--pdf-engine=lualatex', '-o', f'{NAME}.tex'],
                   cwd=build, env=env, check=True)
    for _ in range(2):              # the second run writes the contents and the bookmarks
        done = subprocess.run([lualatex, '--interaction=nonstopmode', '--halt-on-error', f'{NAME}.tex'],
                              cwd=build, env=env, capture_output=True)
        if done.returncode:
            fail(f'lualatex failed; see {build}/{NAME}.log')
    log = read(os.path.join(build, f'{NAME}.log'))
    missing = sorted(set(re.findall(r'Missing character: There is no (.+?) \(', log)))
    if missing:
        fail(f'the fonts lack {", ".join(missing)}; see {build}/{NAME}.log')

    raw = open(os.path.join(build, f'{NAME}.pdf'), 'rb').read()
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    temporary = args.out + '.tmp'
    with open(temporary, 'wb') as fh:
        fh.write(raw)
    os.replace(temporary, args.out)
    digest = hashlib.sha256(raw).hexdigest()
    pages = re.search(r'Output written on .*?\((\d+) pages', log, re.S)
    print(f'{args.out}: {len(raw)} bytes, {pages.group(1) if pages else "?"} pages, sha256 {digest}')
    pinned = set()
    records = os.path.join(ROOT, 'literature', f'{NAME}.jsonl')
    if os.path.isfile(records):
        for line in read(records).splitlines():
            if line.strip():
                pinned |= {e.get('sha256') for e in json.loads(line)['subject'] if e.get('type') == 'pdf'}
    if pinned and pinned != {digest}:
        versions = [subprocess.run([tool, '--version'], capture_output=True, text=True).stdout.split('\n')[0]
                    for tool in (pandoc, lualatex)]
        versions = [v.removeprefix('This is ') for v in versions]
        print(f'ladder_pdf: the records in literature/{NAME}.jsonl pin {", ".join(sorted(map(str, pinned)))}, '
              f'which {PINNED_WITH} make; {" and ".join(versions)} make other bytes, so the overlay will '
              'refuse this PDF', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
