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
| `fluid-blowup-ladder.jsonl` | *The blowup ladder, levels 0 to 8*, the PDF that [`book/tooling/ladder_pdf.py`](../book/tooling/ladder_pdf.py) builds | 36 |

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
of every level and gives the De Gregorio statement, chapter 34 of the book, on levels 0 to 3.5 and 4.5, and chapter
1, which states the theorems of levels 5 to 7. Each level's statement in words is linked to the theorem the README
names for the level, without a relation, since we did not compare the words with the Lean, and each Lean statement
the PDF quotes is an exact match of its theorem. Its passages are quotes of the PDF's text.

To check the files, install the checker in a virtual environment and run it from the root of the repository:

```sh
pip install "git+https://github.com/mathlib-initiative/literature-links@v1.0.2"
literature-links validate literature/*.jsonl
literature-links scan literature/*.jsonl
```

Both commands work offline and check the format, not the mathematics. `scan` prints
`91 annotations from 8 files; 0 problems`. We name the files, since the folders `clauses/` and `sheets/` hold JSON
files of another kind. Without an installation, the copy of the package that the overlay ships runs the same two
commands, with Python 3.11 or later: `PYTHONPATH=pdf-overlay/tools python3 -B -m literature_links scan literature/*.jsonl`.
That copy is version 1.0.1.

## Statement sheets

[`sheets/`](sheets) has one PDF for each level of the ladder, `level-0.pdf` to `level-8.pdf` with `level-2.5.pdf`,
`level-3.5.pdf` and `level-4.5.pdf` between them, and `ladder-sheets.pdf` with all twelve. A sheet quotes the source
theorem with its page, prints the Lean theorem from its file with its axioms, and matches the two clause by clause.
A row has words of the source, the Lean text that states them with its file and line, a grade and a reason. The
grades are Same; Same, different form; Better in Lean; Less in Lean; Not in the paper; Not in Lean. For levels 0 to
3, level 2.5 among them, and for the theorems of Alpöge and Buckmaster the source is our own ladder text, and those
sheets say so. For levels 3.5 and 4.5 the sources are the arXiv versions of the papers of Lushnikov, Silantyev and
Siegel, of Chen, and of Choi, Hou, Kiselev, Luo, Šverák and Yao.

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
below; a passage whose PDF is in no such folder is reported as not checked. `--leanpde DIR` names a checkout of
LeanPDE in place of `.lake/packages/LeanPDE`, and its quotes are reported as not checked only when there is no
checkout. With the papers and the checkout it prints
`12 levels, 214 rows; 433 Lean quotes and 113 cited lines at their lines, 79 passages on their pages`.
`python3 scripts/statement_sheets.py --check` builds in a temporary folder and fails when a sheet is stale. The
script checks the quotes, not the grades: whether a row is graded rightly is for a reader to judge.

After a change to the Lean sources, `python3 scripts/statement_sheets.py --relocate` writes the new line numbers
into `clauses/`, in the fields and in the reasons and notes that name a line, and builds the sheets again. It
follows a text that is still in its file and stops at one that is gone.

The script also writes [`docs/sheets/`](../docs/sheets), for the site of the repository: a copy of the thirteen PDFs
and `index.html`, a page with a line for each sheet. `--check` fails when the copy differs from `sheets/`.

## Proofs in words

[`informal/`](informal) has a proof in words, as a PDF, of each of the two theorems that follow OpenAI's papers. It
is written so that a mathematician can read the whole proof in an afternoon. The proof in words is shorter than the
paper, about 47 pages where the papers have 57 and 166, and it aims to say every step; an appendix with the Lean
statements of the key lemmas follows it. Where a step of the text is a deduction on paper from Lean theorems, and
not itself a Lean theorem, the text says so.

| PDF | Theorem | Pages | Sections | Appendix |
| --- | --- | ---: | ---: | --- |
| [`informal/openai-euler.pdf`](informal/openai-euler.pdf) | `Euler.exists_compact_smooth_euler_singularity` of level 6: Theorem 1.1 of OpenAI, *Finite time blowup for the Euler equation* | 77 | 16 | 13 lemmas, 81 rows, from page 48 |
| [`informal/openai-navier-stokes.pdf`](informal/openai-navier-stokes.pdf) | `NavierStokes.Comparator.navier_stokes_breakdown_R3` and `navier_stokes_breakdown_periodic` of level 7: Theorem 1.1 and Corollary 10.6 of OpenAI, *Finite time blowup for Navier–Stokes* | 113 | 15 | 12 lemmas, 165 rows, from page 49 |

Each PDF states the theorem in mathematics and as Lean states it, gives the strategy with a figure of the steps,
and then has one section for each step of the default Lean route: what the step proves, why the argument needs it,
the idea of its proof and the key estimates. A section on the differences lists where the Lean proof takes another
route than the paper, with the theorem of the `Original` library where there is one. Three things are checked or
measured, and they are what this text adds to a paper.

- *Every step is tied to Lean.* A section ends with the Lean declarations that prove its claims, each with its file
  and line, and with the place in the paper. The script checks that each declaration is declared on that line and
  that the main theorems use it, and that each equation number, theorem, lemma or section that a link to the paper
  names is on the pages it gives. The Lean statements that the PDF prints are cut from the Lean files by the
  script, never retyped.
- *The coverage is measured.* [`tooling/graph`](../tooling/graph) computes the dependency closure of the main
  theorems: the declarations of this repository, LeanPDE, SymLean and FloatLib that they use, with their source
  lines. A table in the last section says, for each section, how much of the closure lies in the Lean folders it
  describes, and how much lies behind the declarations it names, that is, is used by the main theorems only through
  them. For the Euler proof the two shares are 100.0% and 31.0% of 148,156 lines, for the Navier–Stokes proof 100.0%
  and 44.6% of 237,222 lines. The second share is small because the closure is flat: most lemmas are used by
  several others, so few lines lie behind any single statement. The section says what is left out.
- *The key lemmas are graded.* The appendix sets the statement in words of each key lemma against its Lean
  statement, clause by clause, with four grades of the statement sheets: Same; Same, different form; Better in
  Lean; Less in Lean. Between two grades it takes the less favourable one, and the reason says why.

The sources are in [`informal/openai-euler/`](informal/openai-euler) and
[`informal/openai-navier-stokes/`](informal/openai-navier-stokes): the sections `NN-*.md`, in Markdown with LaTeX
formulas; `lemmas.json`, the appendix; `proof.json`, the title, the paper and the arrows of the figure;
`roots.tsv`, the main theorems as a roots file of `tooling/graph`; and `closure.tsv` and `uses.tsv`, the closure.
The docstring of the script describes the four kinds of links (to a Lean declaration, to a place in the paper, to
a section, to a lemma of the appendix) and the three paragraphs with a fixed beginning (`**Lean.**`, `**Code.**`,
`**Lean statement.**`). One command checks the sources and writes the PDFs:

```sh
python3 scripts/informal_proofs.py
```

It needs pandoc (the `PANDOC` variable, else `pandoc` on the path), LuaLaTeX with the Latin Modern and DejaVu fonts,
`dot` of Graphviz and `pdftotext`, and no Lean build. It reuses the code of `scripts/statement_sheets.py`, which it
imports. `--pdf-dir DIR` names a folder with the PDFs of the two papers, as for the statement sheets; without it
the labels of the links to the papers are reported as not checked. The links to LeanPDE, SymLean and FloatLib are
checked against their checkouts in `.lake/packages/`. With all of these it prints

```
openai-euler: 16 sections, 13 lemmas with 81 rows; 216 Lean links and 158 Lean quotes at their lines, 29 statements cut from their files; 117 links to the paper within its 57 pages, 117 with their labels on their pages
openai-navier-stokes: 15 sections, 12 lemmas with 165 rows; 304 Lean links and 434 Lean quotes at their lines, 43 statements cut from their files; 172 links to the paper within its 166 pages, 172 with their labels on their pages
```

each followed by a line with the size of the closure and the two shares. `--data` checks the sources and stops
before pandoc. `--check` builds in a temporary folder and fails when a PDF is stale. The build stops when the
fonts lack a character, when a line or a page is too long, when the figure does not fit its page, and when a page
ends with a heading. The script checks the links and the quotes. It cannot check a grade, or that a section says
what its declarations prove: that is for a reader to judge.

After a change to the Lean sources, `python3 scripts/informal_proofs.py --relocate` writes the new line numbers into
the sections and into `lemmas.json`. The closure is measured on the compiled library, so after a build we run the
graph tool, make a report with the roots file of each proof, and let the script read it:

```sh
tooling/graph/run.sh .lake/graph
python3 tooling/graph/proofgraph.py --export .lake/graph/export --groups tooling/graph/groups.tsv --src . \
  --src .lake/packages/LeanPDE=LeanPDE --src .lake/packages/SymLean=SymLean --src .lake/packages/floatlib=FloatLib \
  --roots literature/informal/openai-euler/roots.tsv --out .lake/graph/report-euler
python3 scripts/informal_proofs.py --graph openai-euler=.lake/graph/report-euler --export .lake/graph/export
```

and the same for `openai-navier-stokes`. The closures in this folder were measured on 2026-11-13, on the tree of
commit `e07bcff65e`.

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
