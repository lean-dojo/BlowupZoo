#!/usr/bin/env python3
"""The annotation files of the PDF overlay (pdf-overlay/), written from literature/*.jsonl, and the
copy of the overlay that the site of the repository serves (docs/overlay/).

The overlay is the viewer of formal-companion (`cf overlay`). It reads Literature Links records from
annotations/<source>/<passage>/, one file per record, with formal-companion's extension on each end:
the size and page count of the PDF, and for each declaration its kind, its statement and its lines
on GitHub. We edit only literature/, and this script writes annotations/ from it:

  python3 scripts/literature_overlay.py write --formal-companion DIR [--pdf-dir DIR]... [--checkout URI=DIR]...
  python3 scripts/literature_overlay.py check ...    compare with annotations/ instead of writing

It reads the PDF of each source as <citation id>.pdf in a --pdf-dir (default .lake/overlay-pdf, where
the overlay caches it), checked against the sha256 of the records, for its size, its page count and
the box of each passage that literature/ locates by a quote, which the viewer cannot draw. A PDF
`uri` that is a relative reference, as for the ladder PDF that book/tooling/ladder_pdf.py builds, is
written relative to each annotation file. It reads each declaration at the revision its record
names, with git, in this repository and in a LeanPDE checkout (default .lake/packages/LeanPDE), and
cuts its statement with adapters/leansnippets.py of formal-companion, as `cf overlay export` does.
With --worktree it reads the files of the working trees instead: for a tree that is not committed
yet, whose commit will be the revision the records name. Sources with no PDF (Evans, and
Constantin, Lax and Majda) have no overlay and are left out.

The viewer shows one note per passage and prints the relation of a link only for a proof step. So
the note of a passage here is the notes of its records, each led by its relation and, when the
passage has several records, by its declarations. A declaration whose relation is relatedMatch is
listed under "Related"; the others are key declarations, shown with their statements.

Run `cf overlay sync .` and `cf overlay check .` after `write`. Then

  python3 scripts/literature_overlay.py site [--pdf-dir DIR]...    write docs/overlay/
  python3 scripts/literature_overlay.py site --check ...           compare with docs/overlay/

builds the static copy of the viewer for the sources whose PDF we may publish (PUBLISHED below), each
in its own folder docs/overlay/<mount>/, with pdf-overlay/tools/build_site.py: the viewer shows one
source at a time and that tool reads one configuration, so each mount is built in a temporary copy
of pdf-overlay/ and annotations/ whose configuration names that source. Beside each PDF it writes
the license and attribution of the PDF, and docs/overlay/index.html lists the mounts. The PDF of a
source is <citation id>.pdf in a --pdf-dir, in literature/, or the copy already in docs/overlay/. It
needs Python 3.11, like the tools of pdf-overlay/, and starts no server.
"""
import argparse, hashlib, html, importlib.util, json, os, re, shutil, subprocess, sys, tempfile, unicodedata
from xml.etree import ElementTree

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NAMESPACE = 'org.mathlib-initiative.formal-companion.overlay'
OUT = 'annotations'
GITHUB = 'https://github.com/Robertboy18/BlowupZoo'
CHECKOUTS = {GITHUB: '.',
             'https://github.com/Robertboy18/PDEAtlas': '.lake/packages/LeanPDE'}
# the words of the viewer (RELATION_WORDS in pdf-overlay/viewer/viewer-core.js)
WORDS = {'exactMatch': 'exact match', 'closeMatch': 'close match', 'broadMatch': 'broader',
         'narrowMatch': 'narrower', 'hasPart': 'in part', 'relatedMatch': 'related',
         'noMatch': 'no match'}
UNSAFE = re.compile(r'[^A-Za-z0-9._-]')
XHTML = '{http://www.w3.org/1999/xhtml}'

# --- the copy for the site ---------------------------------------------------------------------
SITE = 'docs/overlay'
# The sources whose PDF we may publish with the site; literature/README.md has the license of the
# PDF of every source. `mount` is the folder of the viewer under docs/overlay/, `lede` the line
# the viewer shows under the title (default: that of pdf-overlay/overlay.config.json, when it
# names the source), `summary` the line of docs/overlay/index.html, and `notice` the text written
# beside the PDF.
PUBLISHED = {
    'fluid-blowup-ladder': {
        'mount': 'ladder',
        'license': 'Apache-2.0',
        'summary': 'Our own text: the section “What it covers” of the README and chapters 34 and 1 of the '
                   'book, which state the theorem of every level. Apache License 2.0, the license of the '
                   'repository.',
        'notice': '{file}\n\n'
                  '"{title}" is a text of the repository BlowupZoo,\n'
                  f'{GITHUB}: the section "What it covers" of its README\n'
                  'and chapters 34 and 1 of its book, set as one PDF by book/tooling/ladder_pdf.py. The\n'
                  'repository has the same file as literature/{file}.\n\n'
                  'It is distributed under the Apache License, Version 2.0, like the rest of the repository:\n'
                  'https://www.apache.org/licenses/LICENSE-2.0\n\n'
                  '{bytes} bytes, sha256 {sha256}.\n\n'
                  'SPDX-License-Identifier: Apache-2.0\n',
    },
    'hou-wang-yang-2026': {
        'mount': 'hou-wang-yang',
        'license': 'CC-BY-4.0',
        'lede': '{short}, arXiv:{arxiv}. © the authors, CC BY 4.0; the file of arXiv, unchanged. Each '
                'passage we link, with the Lean declarations that state it.',
        'summary': '{authors}, arXiv:{arxiv}. © the authors, who distribute the paper under the '
                   'Creative Commons Attribution 4.0 International license. The file is the one of arXiv, '
                   'unchanged.',
        'notice': '{file}\n\n'
                  '{authors}, "{title}",\n'
                  'arXiv:{arxiv}, {date}.\n'
                  '{url}\n\n'
                  'Copyright the authors. The authors distribute the paper under the Creative Commons\n'
                  'Attribution 4.0 International license (CC BY 4.0):\n'
                  'https://creativecommons.org/licenses/by/4.0/\n'
                  'The license comes with no warranties (its Section 5).\n\n'
                  'This file is the PDF that arXiv serves at {uri}, unchanged:\n'
                  '{bytes} bytes, sha256 {sha256}.\n'
                  'The viewer draws boxes over its pages and does not change the file. The file is not under\n'
                  'the Apache License of the repository BlowupZoo, which publishes it here.\n\n'
                  'SPDX-License-Identifier: CC-BY-4.0\n',
    },
}
LICENSES = {'Apache-2.0': ('Apache License 2.0', 'https://www.apache.org/licenses/LICENSE-2.0'),
            'CC-BY-4.0': ('CC BY 4.0', 'https://creativecommons.org/licenses/by/4.0/')}
MONTHS = ['January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October',
          'November', 'December']
LINK = 'Open the annotated PDF'
# The pages of docs/overlay/, in the form of docs/reproducibility.html: the style sheets of
# docs/assets and no script. `up` leads to docs/.
PAGE = """<!DOCTYPE html>

<html lang="en">
<head>
<meta charset="utf-8"/>
<meta content="width=device-width, initial-scale=1" name="viewport"/>
<meta content="Robert Joseph George" name="author"/>
<meta content="{description}" name="description"/>
<title>{title} · BlowupZoo</title>
<link href="{up}assets/leanpde-favicon.png" rel="icon" type="image/png"/>
<link href="{up}assets/reader.css" rel="stylesheet"/>
<link href="{up}assets/reproducibility.css" rel="stylesheet"/>
</head>
<body>
<a class="skip" href="#record">Skip to the text</a>
<header class="masthead"><a class="project" href="{up}index.html"><img alt="LeanPDE" class="logo-light" height="318" src="{up}assets/leanpde-light.webp" width="1352"/></a><a class="record-return" href="{back}">{back_text}</a></header>
<main class="record-page" id="record" tabindex="-1"><article>
<h1>{title}</h1>
{body}
</article></main>
</body>
</html>
"""
# the link that build_site.py keeps in the index of a mount; it writes this block again
BLOCK = ('<!-- formal-companion-overlay-link -->\n'
         f'<p class="formal-companion-overlay-link"><a href="viewer/index.html">{LINK}</a></p>\n'
         '<!-- /formal-companion-overlay-link -->')


def fail(message):
    sys.exit(f'literature_overlay: {message}')


def run(*argv):
    done = subprocess.run(argv, capture_output=True)
    if done.returncode:
        fail(f'{" ".join(argv)}: {done.stderr.decode(errors="replace").strip()}')
    return done.stdout


# --- the PDFs ----------------------------------------------------------------------------------

def pdf_facts(path, sha256):
    try:
        raw = open(path, 'rb').read()
    except OSError:
        fail(f'{path} is missing; fetch it from the uri of its records')
    if hashlib.sha256(raw).hexdigest() != sha256:
        fail(f'{path} is not the PDF of the records (sha256 {sha256})')
    pages = re.search(rb'^Pages:\s+(\d+)', run('pdfinfo', path), re.M)
    return {'bytes': len(raw), 'pages': int(pages.group(1))}


def squash(text):
    return ''.join(unicodedata.normalize('NFKC', text).split())


def quote_region(path, page, quote):
    """The rect of the words of the page that spell the quote, in page fractions, and one quad per
    line when they take several lines."""
    raw = run('pdftotext', '-bbox-layout', '-f', str(page), '-l', str(page), path, '-')
    # pdftotext writes some glyphs of math fonts as control characters, which XML does not allow
    tree = ElementTree.fromstring(re.sub(rb'[\x00-\x08\x0b\x0c\x0e-\x1f]', b' ', raw))
    box = tree.find(f'.//{XHTML}page')
    width, height = float(box.get('width')), float(box.get('height'))
    words = [(squash(w.text or ''), n, [float(w.get(k)) for k in ('xMin', 'yMin', 'xMax', 'yMax')])
             for n, line in enumerate(box.iter(f'{XHTML}line')) for w in line.iter(f'{XHTML}word')]
    target = squash(quote['exact'])
    found = []
    for i in range(len(words)):
        text, j = '', i
        while j < len(words) and len(text) < len(target):
            text += words[j][0]
            j += 1
        if text.startswith(target):          # the last word may carry punctuation the quote leaves out
            found.append(words[i:j])
    if len(found) != 1:
        fail(f'{path} page {page}: the quote {quote["exact"]!r} is on it {len(found)} times')

    def fractions(boxes, pad=2.0):
        x0, y0 = max(0.0, min(b[0] for b in boxes) - pad), max(0.0, min(b[1] for b in boxes) - pad)
        x1, y1 = min(width, max(b[2] for b in boxes) + pad), min(height, max(b[3] for b in boxes) + pad)
        return [round(x0 / width, 6), round(y0 / height, 6), round(x1 / width, 6), round(y1 / height, 6)]

    x0, y0, x1, y1 = fractions([b for _, _, b in found[0]])
    rect = [x0, y0, round(x1 - x0, 6), round(y1 - y0, 6)]
    lines = sorted({n for _, n, _ in found[0]})
    if len(lines) == 1:
        return rect, None
    quads = []
    for line in lines:
        a, b, c, d = fractions([box for _, n, box in found[0] if n == line])
        quads.append([a, b, c, b, c, d, a, d])
    return rect, quads


# --- the Lean ----------------------------------------------------------------------------------

class Lean:
    def __init__(self, snippets, checkouts, worktree=False):
        self.snippets, self.checkouts, self.worktree = snippets, checkouts, worktree
        self.files, self.indexes = {}, {}

    def lines(self, uri, version, path):
        key = (uri, version, path)
        if key not in self.files:
            where = self.checkouts.get(uri)
            if where is None:
                fail(f'no checkout of {uri}; pass --checkout {uri}=DIR')
            if self.worktree:                # the files as they are, which the next commit will hold
                try:
                    with open(os.path.join(where, path), encoding='utf-8') as fh:
                        self.files[key] = fh.read()
                except OSError:
                    fail(f'{where} has no {path}')
            else:
                done = subprocess.run(['git', '-C', where, 'show', f'{version}:{path}'], capture_output=True)
                if done.returncode:
                    fail(f'{where} has no {path} at {version}: fetch that commit there, or pass --worktree')
                self.files[key] = done.stdout.decode('utf-8')
        return self.files[key].split('\n')

    def index(self, uri, version, path):
        key = (uri, version, path)
        if key not in self.indexes:
            self.indexes[key] = self.snippets.index_text('\n'.join(self.lines(uri, version, path)))
        return self.indexes[key]

    def object_end(self, end, role):
        """The end with its role and the overlay's extension: the declaration, its statement, its lines."""
        location = end.get('location') or {}
        name, module = location.get('declaration'), location.get('module')
        if end.get('type') != 'lean' or not module:
            return end
        path = module.replace('.', '/') + '.lean'
        uri, version = end['uri'], end['version']
        ext = {}
        if name:
            hit = self.index(uri, version, path).get(name)
            if hit is None:
                fail(f'{name} is not declared in {path} at {version}')
            line, text = hit
            match = self.snippets.DECL_RE.match(self.lines(uri, version, path)[line - 1])
            ext['declaration'] = {'id': name, **({'kind': match.group('kw').split()[0]} if match else {})}
        if location.get('lines'):
            first, last = location['lines'][0], location['lines'][-1]
            lines = self.lines(uri, version, path)
            if last > len(lines) or (name and first < line):
                fail(f'lines {first} to {last} of {path} at {version} are not in {name}')
            line, text = first, '\n'.join(lines[first - 1:last])
            fragment = f'L{first}' if first == last else f'L{first}-L{last}'
        elif not name:
            return end
        else:
            fragment = f'L{line}'
        snippet = {'text': text, 'line': line}
        if text.endswith(self.snippets.MARKER):
            snippet['truncated'] = True
        ext['snippet'] = snippet
        ext['destination'] = {'resolution': 'exact', 'href': f'{uri}/blob/{version}/{path}',
                              'fragment': fragment}
        out = {k: v for k, v in end.items() if k != 'extensions'}
        out['role'] = role
        out['extensions'] = {**end.get('extensions', {}), NAMESPACE: ext}
        return out


# --- the records -------------------------------------------------------------------------------

def is_pdf(end):
    return end.get('type') == 'pdf' and isinstance(end.get('sha256'), str)


def note_of(records):
    """One note for a passage: the notes of its records, each led by its relation (and declarations)."""
    if records[0].get('kind') == 'proof_step':
        return records[0].get('note')
    parts = []
    for record in records:
        word = WORDS.get(record.get('relation'), record.get('relation') or '')
        if len(records) > 1:
            names = ', '.join(e['location']['declaration'] for e in record['object']
                              if (e.get('location') or {}).get('declaration'))
            head = f'{names} ({word})' if word else names
        else:
            head = word[:1].upper() + word[1:]
        note = record.get('note')
        parts.append(f'{head}: {note}' if head and note else head or note or '')
    return ' '.join(parts)


def overlay_record(record, note, lean, facts, pdf, path):
    role = 'support' if record.get('relation') == 'relatedMatch' else 'key'
    subject = []
    for end in record['subject']:
        end = dict(end)
        if not re.match(r'[A-Za-z][A-Za-z0-9+.-]*:', end['uri']):
            # a reference relative to the file in literature/, made relative to the annotation file
            target = os.path.normpath(os.path.join('literature', end['uri']))
            end['uri'] = os.path.relpath(target, os.path.dirname(path)).replace(os.sep, '/')
        location = end.get('location') or {}
        ext = {'source_id': end['citation']['id'], 'bytes': facts['bytes'],
               'physical_page_count': facts['pages']}
        if 'quote' in location:
            rect, quads = quote_region(pdf, location['page'], location['quote'])
            end['location'] = {'page': location['page'], 'rect': rect}
            if quads:
                ext['quads'] = quads
        end['extensions'] = {**end.get('extensions', {}), NAMESPACE: ext}
        subject.append(end)
    out = {k: record[k] for k in ('id', 'kind', 'status', 'relation') if k in record}
    if note:
        out['note'] = note
    out['subject'] = subject
    absent = record.get('relation') == 'noMatch'
    out['object'] = [end if absent else lean.object_end(end, role) for end in record['object']]
    if 'extensions' in record:
        out['extensions'] = record['extensions']
    return out


def dump(value, indent=''):
    """JSON with a two-space indent and each array of scalars on one line."""
    inner = indent + '  '
    if isinstance(value, dict) and value:
        rows = (f'{inner}{json.dumps(k, ensure_ascii=False)}: {dump(v, inner)}' for k, v in value.items())
        return '{\n' + ',\n'.join(rows) + '\n' + indent + '}'
    if isinstance(value, list) and any(isinstance(v, (dict, list)) for v in value):
        return '[\n' + ',\n'.join(inner + dump(v, inner) for v in value) + '\n' + indent + ']'
    return json.dumps(value, ensure_ascii=False, separators=(', ', ': '))


def stem(text, limit=100):
    out = UNSAFE.sub('-', text)[:limit]
    return '-' + out[1:] if out.startswith('.') else out


def find_pdf(pdf_dirs, source_id):
    for where in pdf_dirs:
        if os.path.isfile(os.path.join(where, f'{source_id}.pdf')):
            return os.path.join(where, f'{source_id}.pdf')
    fail(f'no {source_id}.pdf in {", ".join(pdf_dirs)}; fetch it from the uri of its records')


def files(lean, pdf_dirs):
    """{path: bytes} of every annotation file: one folder per passage, so that all the files of a
    source are at one depth and a relative `uri` is spelt the same in each."""
    out, facts = {}, {}
    for name in sorted(os.listdir(os.path.join(ROOT, 'literature'))):
        if not name.endswith('.jsonl'):
            continue
        with open(os.path.join(ROOT, 'literature', name), encoding='utf-8') as fh:
            records = [json.loads(line) for line in fh if line.strip()]
        records = [r for r in records if any(is_pdf(e) for e in r['subject'])]
        items = {}
        for record in records:
            items.setdefault(record['id'], []).append(record)
        for item, group in items.items():
            source = next(e for e in group[0]['subject'] if is_pdf(e))
            source_id = source['citation']['id']
            pdf = find_pdf(pdf_dirs, source_id)
            if source_id not in facts:
                facts[source_id] = pdf_facts(pdf, source['sha256'])
            note = note_of(group)
            leaf = stem(item.split(':', 1)[-1])
            for number, record in enumerate(group, 1):
                names = [(e.get('location') or {}).get('declaration') for e in record['object']]
                last = next((name.rsplit('.', 1)[-1] for name in names if name), '')
                path = f'{OUT}/{source_id}/{leaf}/{number}{"-" + stem(last, 80) if last else ""}.json'
                if path.lower() in {p.lower() for p in out}:
                    fail(f'two records would be written to {path}')
                value = overlay_record(record, note, lean, facts[source_id], pdf, path)
                out[path] = (dump(value) + '\n').encode('utf-8')
    return out


def on_disk(folder=OUT):
    out = {}
    for parent, _, names in os.walk(os.path.join(ROOT, folder)):
        for name in names:
            path = os.path.join(parent, name)
            out[os.path.relpath(path, ROOT).replace(os.sep, '/')] = open(path, 'rb').read()
    return out


def settle(new, old, folder, check):
    """Write the files of `new` under a folder of the repository and remove its other files, or with
    `check` name the files that differ. Returns the paths that differ."""
    stale = sorted(p for p in set(old) | set(new) if old.get(p) != new.get(p))
    if check:
        for path in stale:
            print(f'{"missing" if path not in old else "extra" if path not in new else "changed"}: {path}')
        return stale
    for path in stale:
        full = os.path.join(ROOT, path)
        if path in new:
            os.makedirs(os.path.dirname(full), exist_ok=True)
            with open(full, 'wb') as fh:
                fh.write(new[path])
        else:
            os.remove(full)
    for parent, _, _ in sorted(os.walk(os.path.join(ROOT, folder)), reverse=True):
        if not os.listdir(parent):
            os.rmdir(parent)
    return stale


# --- the copy for the site -----------------------------------------------------------------------

def sources_of(annotations):
    """{source id: (its PDF end in an annotation file, the number of its passages)} of annotations/."""
    out = {}
    for path, raw in sorted(annotations.items()):
        record = json.loads(raw)
        for end in record['subject']:
            source_id = (end.get('extensions') or {}).get(NAMESPACE, {}).get('source_id')
            if source_id:
                first, items = out.get(source_id, (end, set()))
                out[source_id] = (first, items | {record['id']})
    return {source_id: (end, len(items)) for source_id, (end, items) in out.items()}


def words_of(end, passages, file):
    """What the texts of PUBLISHED may name: the citation of a PDF end and the facts of its file."""
    citation, ext = end['citation'], end['extensions'][NAMESPACE]
    names = [f'{a["given"]} {a["family"]}' for a in citation.get('author', []) if 'family' in a]
    short = [f'{" ".join(part[0] + "." for part in a["given"].split())} {a["family"]}'
             for a in citation.get('author', []) if 'family' in a]
    date = (citation.get('issued') or {}).get('date-parts', [[]])[0]
    return {
        'file': file, 'title': citation['title'], 'bytes': ext['bytes'], 'pages': ext['physical_page_count'],
        'sha256': end['sha256'], 'uri': end['uri'], 'url': citation.get('URL', ''), 'passages': passages,
        'arxiv': (end.get('identifiers') or {}).get('arxiv', ''),
        'authors': ', '.join(names[:-1]) + (' and ' if names[1:] else '') + names[-1] if names else '',
        'short': ', '.join(short[:-1]) + (' and ' if short[1:] else '') + short[-1] if short else '',
        'date': f'{date[2]} {MONTHS[date[1] - 1]} {date[0]}' if len(date) == 3 else '',
    }


def site_pdf(pdf_dirs, source_id, mount, sha256):
    """The PDF of a source: the first file of that name with the sha256 of the records."""
    places = [os.path.join(where, f'{source_id}.pdf') for where in pdf_dirs]
    places += [os.path.join(ROOT, 'literature', f'{source_id}.pdf'),
               os.path.join(ROOT, SITE, mount, f'{source_id}.pdf'),
               os.path.join(ROOT, '.lake', 'overlay-pdf', f'{source_id}.pdf')]
    for path in places:
        if os.path.isfile(path) and hashlib.sha256(open(path, 'rb').read()).hexdigest() == sha256:
            return path
    fail(f'no {source_id}.pdf with the sha256 of the records ({sha256}) in a --pdf-dir, in literature/ '
         f'or in {SITE}/{mount}/; fetch it from the uri of its records')


def page(title, description, up, back, back_text, body):
    return PAGE.format(title=html.escape(title), description=html.escape(description), up=up, back=back,
                       back_text=html.escape(back_text), body=body)


def license_link(license):
    name, href = LICENSES[license]
    return f'<a href="{href}">{name}</a>'


def site_mount(source_id, instance, words, pdf, work):
    """{path under docs/overlay/: bytes} of one mount and of the annotation files beside the mounts:
    what build_site.py writes for a configuration that names this source, and the notice of the PDF."""
    published = PUBLISHED[source_id]
    mount, root = published['mount'], os.path.join(work, published['mount'])
    lede = published['lede'].format(**words) if 'lede' in published else \
        instance.get('lede') if instance['source_id'] == source_id else None
    config = {
        'schema': instance['schema'], 'schema_version': instance['schema_version'],
        'source_id': source_id, 'title': words['title'], **({'lede': lede} if lede else {}),
        'back_link': {'href': '../../index.html', 'text': 'BlowupZoo'},
        'display': instance.get('display', {}),
        'storage_key': f'BlowupZoo-overlay-{source_id}',
        # no `route` and no `serve`: the viewer takes a published PDF from beside this file
        'pdf': {'file_name': words['file'], 'publish': {'license': published['license']}},
        'site': {'output_root': SITE, 'index': f'{mount}/index.html', 'mount': mount, 'link_text': LINK},
    }
    shutil.copytree(os.path.join(ROOT, 'pdf-overlay'), os.path.join(root, 'pdf-overlay'),
                    ignore=shutil.ignore_patterns('__pycache__'))
    shutil.copytree(os.path.join(ROOT, OUT), os.path.join(root, OUT))
    with open(os.path.join(root, 'pdf-overlay', 'overlay.config.json'), 'w', encoding='utf-8') as fh:
        json.dump(config, fh, indent=2, ensure_ascii=False)
        fh.write('\n')
    os.makedirs(os.path.join(root, '.lake', 'overlay-pdf'))
    shutil.copyfile(pdf, os.path.join(root, '.lake', 'overlay-pdf', words['file']))
    os.makedirs(os.path.join(root, SITE, mount))
    body = (f'<p>{html.escape(published["summary"].format(**words))}</p>\n'
            f'<p>{words["pages"]} pages, {words["passages"]} passages linked to Lean declarations. '
            f'The license and the source of the PDF are in <a href="{words["file"]}.LICENSE.txt">'
            f'{words["file"]}.LICENSE.txt</a>, beside <a href="{words["file"]}">the PDF</a>.</p>\n{BLOCK}')
    with open(os.path.join(root, SITE, mount, 'index.html'), 'w', encoding='utf-8') as fh:
        fh.write(page(words['title'], f'{words["title"]}, with the Lean declarations that state its passages.',
                      '../../', '../index.html', 'Annotated PDFs', body))
    done = subprocess.run([sys.executable, '-B', os.path.join(root, 'pdf-overlay', 'tools', 'build_site.py')],
                          capture_output=True, text=True)
    if done.returncode:
        fail(f'build_site.py failed for {source_id}: {(done.stderr or done.stdout).strip()}')
    with open(os.path.join(root, SITE, mount, f'{words["file"]}.LICENSE.txt'), 'w', encoding='utf-8') as fh:
        fh.write(published['notice'].format(**words))
    out = {}
    for parent, _, names in os.walk(os.path.join(root, SITE)):
        for name in names:
            path = os.path.join(parent, name)
            out[os.path.relpath(path, root).replace(os.sep, '/')] = open(path, 'rb').read()
    return out


def site(pdf_dirs, check):
    """Write docs/overlay/, or compare with it: a mount for each source of PUBLISHED, the annotation
    files beside them, as build_site.py lays a site out, and index.html."""
    if sys.version_info < (3, 11):
        fail('`site` runs pdf-overlay/tools/build_site.py, which needs Python 3.11 or later; '
             'run this script with python3.11')
    instance = json.load(open(os.path.join(ROOT, 'pdf-overlay', 'overlay.config.json'), encoding='utf-8'))
    found = sources_of(on_disk())
    new, rows = {}, []
    with tempfile.TemporaryDirectory(prefix='overlay-site-') as work:
        for source_id, published in PUBLISHED.items():
            if source_id not in found:
                fail(f'annotations/ has no record of {source_id}; run `write` first')
            end, passages = found[source_id]
            words = words_of(end, passages, f'{source_id}.pdf')
            pdf = site_pdf(pdf_dirs, source_id, published['mount'], end['sha256'])
            for path, raw in site_mount(source_id, instance, words, pdf, work).items():
                if new.setdefault(path, raw) != raw:
                    fail(f'{path} differs between two mounts')
            rows.append(f'<tr><td><a href="{published["mount"]}/viewer/index.html">'
                        f'{html.escape(words["title"])}</a></td>'
                        f'<td>{html.escape(published["summary"].format(**words))}</td>'
                        f'<td>{words["pages"]} pages, {words["passages"]} passages</td>'
                        f'<td>{license_link(published["license"])}, <a href="{published["mount"]}/'
                        f'{words["file"]}.LICENSE.txt">notice</a></td></tr>')
    body = (
        '<p>The viewer shows a source PDF with each passage that we link outlined. Beside it are the Lean '
        'declarations that state the passage, with their statements and links to their lines on GitHub. '
        f'The links are the files of <a href="{GITHUB}/tree/main/literature"><code>literature/</code></a> '
        'in the repository.</p>\n'
        '<div aria-label="The annotated PDFs" class="table-scroll" role="region" tabindex="0"><table><thead>'
        '<tr><th scope="col">PDF</th><th scope="col">What it is</th><th scope="col">Size</th>'
        '<th scope="col">License of the PDF</th></tr></thead><tbody>\n' + '\n'.join(rows) +
        '\n</tbody></table></div>\n'
        '<p>We link passages of four more sources: the paper of Chen, Hou and Huang, the two papers of '
        'OpenAI and Fefferman’s description of the Clay problem. Their PDFs are not ours to publish, so '
        f'they are not here. <a href="{GITHUB}/blob/main/literature/README.md#the-pdf-overlay">'
        '<code>literature/README.md</code></a> says how to read them in the same viewer on your own '
        'machine.</p>\n'
        '<p>The <a href="../sheets/index.html">statement sheets</a> set the theorem of each level, as its '
        'source states it, against the Lean theorem, clause by clause.</p>')
    new[f'{SITE}/index.html'] = page(
        'Annotated PDFs', 'The blowup ladder and the paper of Hou, Wang and Yang, with the Lean declarations '
        'that state their passages.', '../', '../certified.html', 'What Lean certifies', body).encode('utf-8')
    stale = settle(new, on_disk(SITE), SITE, check)
    size = sum(len(raw) for raw in new.values())
    if check:
        print(f'{len(new)} files in {SITE}/; {len(stale)} differ')
        return 1 if stale else 0
    print(f'{len(new)} files in {SITE}/, {size} bytes; wrote {sum(p in new for p in stale)}, '
          f'removed {sum(p not in new for p in stale)}')
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('command', choices=['write', 'check', 'site'])
    parser.add_argument('--formal-companion', metavar='DIR',
                        help='a checkout of formal-companion, for adapters/leansnippets.py (write, check)')
    parser.add_argument('--pdf-dir', action='append', default=[], metavar='DIR',
                        help='where the PDFs are, as <citation id>.pdf (default .lake/overlay-pdf)')
    parser.add_argument('--checkout', action='append', default=[], metavar='URI=DIR',
                        help='a git checkout of the project at URI that has the commits the records name')
    parser.add_argument('--worktree', action='store_true',
                        help='read the Lean files of the working trees, not the revision the records name')
    parser.add_argument('--check', action='store_true', help='with `site`: compare with docs/overlay/')
    args = parser.parse_args()
    if args.command == 'site':
        return site([os.path.abspath(where) for where in args.pdf_dir], args.check)
    if not args.formal_companion:
        fail(f'`{args.command}` needs --formal-companion DIR')
    checkouts = {uri: os.path.join(ROOT, where) for uri, where in CHECKOUTS.items()}
    for pair in args.checkout:
        uri, _, where = pair.partition('=')
        checkouts[uri] = os.path.abspath(where)
    module = os.path.join(args.formal_companion, 'scripts', 'adapters', 'leansnippets.py')
    spec = importlib.util.spec_from_file_location('leansnippets', module)
    if spec is None or not os.path.isfile(module):
        fail(f'{module} does not exist')
    snippets = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(snippets)

    pdf_dirs = args.pdf_dir or [os.path.join(ROOT, '.lake', 'overlay-pdf')]
    new = files(Lean(snippets, checkouts, args.worktree), pdf_dirs)
    stale = settle(new, on_disk(), OUT, args.command == 'check')
    if args.command == 'check':
        print(f'{len(new)} annotation files; {len(stale)} differ from {OUT}/')
        return 1 if stale else 0
    print(f'{len(new)} annotation files; wrote {sum(p in new for p in stale)}, '
          f'removed {sum(p not in new for p in stale)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
