# Literature links

The files here link passages of the published sources of this repository, and of our own account of the blowup
ladder, to the Lean declarations that state them, in the
[Literature Links](https://github.com/mathlib-initiative/literature-links) format, version 1.0.2. Each file holds
the annotations about one source, one JSON object per line.

| File | Source | Annotations |
| --- | --- | ---: |
| `chen-hou-huang-2021.jsonl` | Chen, Hou and Huang, [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3) | 25 |
| `hou-wang-yang-2026.jsonl` | Hou, Wang and Yang, [arXiv:2509.25116v2](https://arxiv.org/abs/2509.25116v2) | 7 |
| `openai-navier-stokes-2026.jsonl` | OpenAI, *Finite time blowup for Navier–Stokes* | 4 |
| `openai-euler-2026.jsonl` | OpenAI, *Finite time blowup for the Euler equation* | 3 |
| `fefferman-clay.jsonl` | Fefferman, the Clay problem description | 10 |
| `evans-2010.jsonl` | Evans, *Partial Differential Equations*, 2nd ed. | 4 |
| `constantin-lax-majda-1985.jsonl` | Constantin, Lax and Majda, Comm. Pure Appl. Math. 38 (1985) | 2 |
| `fluid-blowup-ladder.jsonl` | *The blowup ladder, levels 0 to 8*, the PDF that [`book/tooling/ladder_pdf.py`](../book/tooling/ladder_pdf.py) builds | 22 |

The subject of an annotation is a passage of the source: a region or a short quote on a page of the PDF that the
main README cites, with the SHA-256 of the file we read. The object is a declaration of this repository or of
LeanPDE on its `main` branch, with its module, and a `lines` range when only one clause of the declaration is
meant. The relation says how the two compare,
in the sense of the [specification](https://github.com/mathlib-initiative/literature-links/blob/v1.0.2/docs/companion.md#relation),
and the note says what differs. The readings (R1), (R2) and so on are those of the statement files in
[`ComparatorChallenges/`](../ComparatorChallenges), which state the main theorems and their definitions under the
same names as the library, and Comparator checks that the two agree. Evans's book and the paper of Constantin, Lax
and Majda are linked to the model problems whose module docs cite them, without a relation, since we did not compare
their text with the Lean statements.

The ladder PDF joins three texts of ours: the section "What it covers" of the main README, which states the theorem
of every level and gives the De Gregorio statement, chapter 34 of the book, on levels 0 to 3, and chapter 1, which
states the theorems of levels 5 to 7. Each level's statement in words is linked to the theorem the README names for
the level, without a relation, since we did not compare the words with the Lean, and each Lean statement the PDF
quotes is an exact match of its theorem. Its passages are quotes of the PDF's text.

To check the files, install the checker in a virtual environment and run it from the root of the repository:

```sh
pip install "git+https://github.com/mathlib-initiative/literature-links@v1.0.2"
literature-links validate literature/*.jsonl
literature-links scan literature/*.jsonl
```

Both commands work offline and check the format, not the mathematics. `scan` prints
`77 annotations from 8 files; 0 problems`. We name the files, since the folders `clauses/` and `sheets/` hold JSON
files of another kind. Without an installation, the copy of the package that the overlay ships runs the same two
commands, with Python 3.11 or later: `PYTHONPATH=pdf-overlay/tools python3 -B -m literature_links scan literature/*.jsonl`.
That copy is version 1.0.1.

## Statement sheets

[`sheets/`](sheets) has one PDF for each level of the ladder, `level-0.pdf` to `level-8.pdf`, and
`ladder-sheets.pdf` with all nine. A sheet quotes the source theorem with its page, prints the Lean theorem from its
file with its axioms, and matches the two clause by clause. A row has words of the source, the Lean text that states
them with its file and line, a grade and a reason. The grades are Same; Same, different form; Better in Lean; Less
in Lean; Not in the paper; Not in Lean. For levels 0 to 3 and for the theorems of Alpöge and Buckmaster the source
is our own ladder text, and those sheets say so.

The rows are in [`clauses/`](clauses/README.md), one JSON file per level; its README has the meaning of the grades
and the rules that keep them the same on every level. One command checks the rows against the sources and writes the
PDFs:

```sh
python3 scripts/statement_sheets.py
```

It needs pandoc (the `PANDOC` variable, else `pandoc` on the path), LuaLaTeX with the Latin Modern and DejaVu fonts
and `pdftotext`, and no Lean build. It stops when a Lean quote does not start on its line, when a line that a reason
or a note names by its number does not have the text that the data records for it, or when the words of a quoted
passage are not on its page. `--pdf-dir DIR` names a folder with the PDFs of the papers, as for the overlay
below, and `--leanpde DIR` a checkout of LeanPDE; without them the quotes of the papers and of LeanPDE are reported
as not checked. With both it prints
`9 levels, 151 rows; 291 Lean quotes and 79 cited lines at their lines, 48 passages on their pages`.
`python3 scripts/statement_sheets.py --check` builds in a temporary folder and fails when a sheet is stale. The
script checks the quotes, not the grades: whether a row is graded rightly is for a reader to judge.

After a change to the Lean sources, `python3 scripts/statement_sheets.py --relocate` writes the new line numbers
into `clauses/`, in the fields and in the reasons and notes that name a line, and builds the sheets again. It
follows a text that is still in its file and stops at one that is gone.

The script also writes [`docs/sheets/`](../docs/sheets), for the site of the repository: a copy of the ten PDFs
and `index.html`, a page with a line for each sheet. `--check` fails when the copy differs from `sheets/`.

## The PDF overlay

[`pdf-overlay/`](../pdf-overlay) shows a source PDF with each passage we link outlined and, beside it, the
declarations that state it, with their statements and links to their lines on GitHub. It is the viewer of
[formal-companion](https://github.com/mathlib-initiative/formal-companion), and it reads the files in
[`annotations/`](../annotations), which `scripts/literature_overlay.py` writes from the files here. It shows the
blowup ladder by default. To open it, run from the root of the repository

```sh
mkdir -p .lake/overlay-pdf && cp literature/fluid-blowup-ladder.pdf .lake/overlay-pdf/
python3 pdf-overlay/tools/serve.py --build
```

and open the viewer at the address `serve.py` prints, `http://127.0.0.1:8000/pdf-overlay/viewer/index.html`. The
ladder PDF is our own text and is committed in this folder; `python3 book/tooling/ladder_pdf.py` rebuilds it with
pandoc and LuaLaTeX and checks it against the SHA-256 the records pin. `serve.py` needs Python 3.11 or later and no
Lean build. It fetches each paper from the `uri` of its records and keeps it in `.lake/overlay-pdf/`. The statements have no hovers and no links inside them, since
those come from a Verso build, which this repository does not have.

The overlay shows one source at a time. `annotations/` holds the five papers with a PDF too, so to show another
source we change `source_id`, `title`, `lede`, `storage_key`, `pdf.file_name`, `pdf.route` and `pdf.publish` in
`pdf-overlay/overlay.config.json`.

| `source_id` | License of the PDF | On the site |
| --- | --- | --- |
| `fluid-blowup-ladder` | Apache 2.0, the license of this repository | yes, in [`docs/overlay/ladder/`](../docs/overlay/ladder) |
| `chen-hou-huang-2021` | arXiv's non-exclusive license to distribute | no |
| `hou-wang-yang-2026` | CC BY 4.0 | yes, in [`docs/overlay/hou-wang-yang/`](../docs/overlay/hou-wang-yang) |
| `openai-navier-stokes-2026` | none stated | no |
| `openai-euler-2026` | none stated | no |
| `fefferman-clay` | © Clay Mathematics Institute | no |

The site of the repository, [`docs/`](../docs), has the viewer for the two sources whose PDF we may publish, each
in a folder of its own with its PDF, and [`docs/overlay/index.html`](../docs/overlay/index.html) lists them. Beside
each PDF a text file states its license and where it comes from. One command writes these folders, and with
`--check` compares them:

```sh
python3 scripts/literature_overlay.py site
```

It runs `pdf-overlay/tools/build_site.py` once for each source, on a temporary copy of `pdf-overlay/` and
`annotations/` whose configuration names that source and publishes its PDF, so the copy on the site asks for
nothing outside its folder. It needs Python 3.11 or later and starts no server. It takes the ladder PDF from this
folder and the paper of Hou, Wang and Yang from `docs/overlay/hou-wang-yang/`, or from a `--pdf-dir DIR`.

After a change to the files here or to a Lean file they name, we write the annotations again, check them and
write the site again:

```sh
python3 scripts/literature_overlay.py write --worktree --formal-companion ~/formal-companion
cf overlay sync .
cf overlay check .
python3 pdf-overlay/tools/check_generated.py
python3 scripts/literature_overlay.py site
```

`write` reads each PDF as `<source_id>.pdf` from `.lake/overlay-pdf/` (or from each `--pdf-dir DIR`). It reads
the Lean files at the revision the records name, `main`, with git, in this repository and in
`.lake/packages/LeanPDE` (or in `--checkout https://github.com/Robertboy18/PDEAtlas=DIR`). With `--worktree` it
reads the files as they are in the two working trees, which is what we want before the commit that will be
`main`. `write` stops at a declaration that is gone and at a quote it cannot find, and `check` in its place
names the files of `annotations/` that would change.

After a change to the three texts of the ladder we build its PDF again with
`python3 book/tooling/ladder_pdf.py --out literature/fluid-blowup-ladder.pdf`, which prints its SHA-256. We put
that in `fluid-blowup-ladder.jsonl` and in the levels of `clauses/` that quote the ladder, and move the quotes that
are now on another page or across two pages. Then the commands above and `python3 scripts/statement_sheets.py`
write the annotations, the site and the sheets again; each stops at a quote that is not on its page.
