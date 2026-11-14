# The book

Thirty-five chapters that explain the Lean proofs of five finite-time blowup results. Part I follows
Levent Alpöge and Tristan Buckmaster: smooth forced blowup for the two-dimensional Boussinesq system
(`boussinesq_smooth_force_blowup`), for the three-dimensional Euler equations
(`euler_smooth_force_blowup`), and for the Boussinesq system started from an explicit odd
temperature through an exactly affine core (`forced_boussinesq_affine_core_blowup`). Part II follows
OpenAI: the Navier–Stokes breakdown alternatives (C) and (D) of the Clay problem
(`navier_stokes_breakdown_R3`, `navier_stokes_breakdown_periodic`) and the unforced Euler
singularity (`exists_compact_smooth_euler_singularity`). An opening part states the results and
compares the two programs, and a closing part reads the Lean, runs the Comparator and ends with
seven levels of the blowup ladder, the model problems from u' = u^p to the model of Luo and Hou at
a wall, in `PowerODE/`, `Burgers/`, `Heat/`, `Wave/`, `Stretching/`, `GeneralizedCLM/` and
`HouLuo/`. The
chapters come with figures, animations and worked examples. Every `[[Name]]` link in `content/chapters`
points to the Lean declaration that proves the step, and every Lean block marked `-- from Module`
is checked against the source.

The default library proves `boussinesq_smooth_force_blowup` from the affine-core theorem
(`AffineCore.StaircaseBlowupStatement.proof`) and the rescaling of the buoyancy constant
(`BoussinesqBlowup.boussinesq_rescale`), in `BoussinesqBlowup/Outline.lean`. Chapters 4 to 11
describe the original planar route to that theorem, the tower of stages with its interval
certificates, which is kept as the library `BoussinesqBlowupOriginal` in
`BoussinesqBlowup/Original/`. The original proofs of the steps of the OpenAI libraries that the
default proofs replaced are kept in the same way, as `EulerOriginal` in `Euler/Original/` and
`NavierStokesOriginal` in `NavierStokes/Original/`. These three libraries are not default targets
(`lake build BoussinesqBlowupOriginal`). The Lean export reads the default libraries only, so a
declaration that exists only in an Original library is written in the chapters as a code name with
the path of its file, not as a `[[Name]]` link. A `-- from Module` block may name a module of an
Original library, such as `BoussinesqBlowup.Original.Outline`.

Build the Lean package first (`lake build` at the top of the checkout), then, from this directory:

```bash
./build.sh                  # figures, parts, link check, Lean export, checks, reader
./build.sh --skip-figures   # reuse the PNG and GIF files in content/assets
./build.sh --skip-lean      # reuse the last Lean export in _build/lean
./build.sh --skip-reader    # everything but the reader, no Node needed
python3 serve.py            # http://127.0.0.1:4717/
```

`BOOK_REPO` names the Lean checkout and defaults to the parent directory, which is right when the
book sits at the top of the checkout. The build needs Python 3 with matplotlib, Pillow, NumPy,
SciPy and mpmath for the figures, and Node with pnpm (through corepack) for the reader.
`FIGURE_JOBS` sets how many figure scripts run at once (default 8). Output goes to `_out`. Source
links on node pages go to `BOOK_REPOSITORY` (default: the checkout's GitHub origin) at
`BOOK_BRANCH` (default `main`).

The reader uses `content/parts.json` to group the chapters. Its module graph covers the six source
roots of the two programs, excluding the separate Hou–Wang–Yang nonuniqueness library below
`NavierStokes/Nonuniqueness`. The dependency graph has a part menu for selecting either program.

`python3 tooling/check_chapters.py` checks the sources without the reader: front matter and the
chapter plan, `content/parts.json`, chapter links and their heading, figure and details anchors,
figure numbers written in the prose, `-- from` blocks, citations, glossary markers, and every
`[[Name]]` against the answer the last `tooling/collect_links.py` run got from the built tree.

The Lean export reads six source folders, BoussinesqBlowup, EulerBlowup and AffineCore for Part I
and Core, NavierStokes and Euler for Part II. They hold eleven of the twenty Lake libraries: the
six named after them, BoussinesqBlowupCertificates, whose generated certificates sit under
`BoussinesqBlowup/Num/Cert`, NavierStokesNonuniqueness under `NavierStokes/Nonuniqueness`, and the
three Original libraries under `BoussinesqBlowup/Original`, `Euler/Original` and
`NavierStokes/Original`. The export skips the modules of the Original libraries, which declare the
names of the default modules again and cannot be imported together with them. It
leaves out the seven model libraries PowerODE, Burgers, Heat, Wave, Stretching, GeneralizedCLM and
HouLuo, the De Gregorio library, and ComparatorChallenges, whose statement files reuse the names of
the solutions. Every phase in
`content/_parts` names its part (`opening`, `alpoge-buckmaster`, `openai` or `closing`), and the
export passes the part on to `data/nodes.json`, so the dependency graph can be drawn for each part
separately.

| Path | Contents |
| --- | --- |
| `content/landing.md` | the overview page |
| `content/parts.json` | the four parts of the book, by chapter number |
| `content/chapters/` | the chapters, one Markdown file each |
| `content/glossary/` | the plain-words glossary, one JSON file per chapter |
| `content/assets/` | figures and animations, and in `figures/` the script that draws each |
| `content/_parts/` | each chapter's references (`refs-chNN.json`) and phase (`phases-chNN.json`) |
| `content/references.json`, `content/phases.json` | bibliography and the declarations shown on node pages, merged from the pool and the parts |
| `tooling/` | reference selection, parts merge, link collection, chapter checks, Lean export |
| `reader/` | the web reader |
