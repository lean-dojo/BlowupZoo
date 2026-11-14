# Clause data of the statement sheets

The files here are the input of [`scripts/statement_sheets.py`](../../scripts/statement_sheets.py), which writes
the PDFs in [`literature/sheets/`](../sheets). A sheet sets the source theorem of one level of the ladder against
the Lean theorem, clause by clause.

| File | Content |
| --- | --- |
| `level-<n>.json` | the comparisons of level `n`, for the levels 0 to 8 of the ladder and 2.5, 3.5 and 4.5 between them |
| `axioms.txt` | the output of the two axiom commands, `lake env lean scripts/PrintAxioms.lean` and `lake env lean scripts/PrintAxiomsModels.lean`, which the script prints on the sheets |

## A level

```json
{
  "level": 4,
  "title": "The De Gregorio model",
  "summary": "Chen, Hou and Huang, Theorem 1",
  "equation": "...",
  "sources": {"chh": {"name": "...", "citation": "...", "pdf": "chen-hou-huang-2021", "sha256": "..."}},
  "scope": "...",
  "comparisons": [...],
  "verdict": "..."
}
```

- `title`, `equation`, `scope`, `verdict` and every other text are Markdown, with formulas between `$`.
- `summary` names the source theorem in the table of the combined PDF.
- `scope` says whether the Lean theorem covers one example, a family or all cases.
- `verdict` is the level in one line.
- A source has a short `name`, a full `citation` and, when its text can be checked, the name `pdf` of its PDF
  (`<pdf>.pdf` in a `--pdf-dir`) with the `sha256` of the file we read. The PDFs are the ones that
  `literature/*.jsonl` pin, and for levels 3.5 and 4.5 the arXiv versions that the citations name:
  `lushnikov-silantyev-siegel-2021.pdf` is arXiv:2010.01201v2, `chen-2020.pdf` is arXiv:1908.09385v1 and
  `choi-hou-kiselev-luo-sverak-yao-2017.pdf` is arXiv:1407.4776v2. The ladder PDF is
  `literature/fluid-blowup-ladder.pdf`.

## A comparison

A level has one comparison for each pair of a source statement and a Lean theorem.

```json
{
  "id": "theorem-1",
  "heading": "Theorem 1 and its Lean statement",
  "passages": [{"key": "T1", "source": "chh", "label": "Theorem 1", "short": "Thm 1", "pages": [3], "quote": "..."}],
  "lean": [{"name": "DeGregorioBlowup.deGregorio_blowup", "file": "ComparatorChallenges/DeGregorioBlowup.lean",
            "line": 144, "proved": {"file": "DeGregorio/Comparator/Solution.lean", "line": 414}, "axioms": true}],
  "rows": [...],
  "notes": ["..."],
  "verdict": "..."
}
```

- A passage is an exact quote of the source on the given `pages`, with its formulas written in LaTeX. `[...]`
  marks an omission. `label` is printed above the quote and `short` under the rows that use it.
- `lean` lists the declarations the sheet prints, by full name. The script cuts each from `file`: a theorem up to
  the `:=` that ends its statement, a definition or a structure whole. `line` is where the declaration starts.
  A `variable` command in scope that binds a name of the declaration is printed above it, since Lean adds its
  binders to the statement.
  `proved` names a second file with the same declaration, usually the library module that proves a theorem of a
  statement file; `strip` lists name prefixes to drop before the two texts are compared. `axioms: true` prints the
  theorem's line of `axioms.txt`.
- An optional `main` names the file whose line numbers the table prints without a path. It defaults to the file
  of the first declaration.
- `notes` are printed under the table, and `verdict` after them with the count of each grade. A note holds an
  argument that a row uses and that is too long for its reason.

## A row

```json
{
  "paper": "There exist some $C_c^\\infty$ initial data on $\\mathbb{R}$",
  "from": "T1",
  "lean": [{"text": "∃ w₀ : ℝ → ℝ, ContDiff ℝ ∞ w₀ ∧ HasCompactSupport w₀",
            "file": "ComparatorChallenges/DeGregorioBlowup.lean", "line": 145}],
  "grade": "Same",
  "why": "A smooth datum with compact support."
}
```

- `paper` is a literal part of the quote of the passage `from`. A row has no `paper` exactly when its grade is
  "Not in the paper".
- An optional `also` lists the same clause in other words of the source, each with its own `paper` and `from`:
  `"also": [{"paper": "a smooth force", "from": "R"}]`. The grade and the reason of the row hold for these
  words too. We use it where the README and the book state one clause in two ways.
- `lean` is a list of quotes of Lean source. Each starts on `line` of `file`, up to white space, and may run over
  several lines. A quote of LeanPDE has `"repo": "LeanPDE"`. A row has no `lean` exactly when its grade is
  "Not in Lean".
- `grade` is one of the six below, and `why` says why in a few sentences.
- `cited` backs the line numbers that `why` names. A reason may name a line of a Lean file, as `(line 79)`,
  `(lines 45 to 55)` or `` `Euler/Outline.lean:286` ``. For each such number `cited` has the file, the line and the
  text of that line, with `"repo": "LeanPDE"` for a file of LeanPDE:

  ```json
  "cited": [{"file": "ComparatorChallenges/DeGregorioBlowup.lean", "line": 79,
             "text": "def HasHilbertTransformAt (f : ℝ → ℝ) (x v : ℝ) : Prop :="}]
  ```

  A number without a file in the reason is a line of the file that its entry names, usually the `main` file. A
  comparison has a `cited` of its own for its `notes`, its `heading` and its `verdict`, and a level for its `scope`
  and its `verdict`.

| Grade | Meaning |
| --- | --- |
| Same | the Lean clause states the clause of the source |
| Same, different form | the Lean theorem has the clause in another form: the two are equivalent, or the clause follows from the Lean clauses, and the row names the argument |
| Better in Lean | Lean assumes less or proves more in this clause, and the difference is mathematical content |
| Less in Lean | the Lean theorem assumes more, or states a part or a special case of the clause |
| Not in the paper | a conclusion of the Lean theorem that the source theorem does not state |
| Not in Lean | a clause of the source theorem that the Lean theorem does not state |

A grade is about the mathematics, not the notation. An extra hypothesis in Lean is "Less in Lean", unless the
setting of the source implies it, and then the row says so. Four rules hold on every level. Between two grades
that they leave open we take the less favourable one and say why.

- **Total functions.** A Lean function has a value at every argument. A clause that Lean states on a larger set
  than the source is "Better in Lean" only when the extra part is mathematical content: at level 0 the theorem
  states the equation at negative times too. When the extra part comes from the values of a total function at
  points where the theorem does not assert the equation, the row is "Same, different form" and says so: at level 1
  the bound holds at every point of the plane, and the theorem asserts a solution for `0 < t < T` only.
- **Arguments.** Where the clause of the source follows from the clauses of the Lean theorem, or the two are
  equivalent, only by a further argument, the row is "Same, different form" and names the argument: a theorem of
  the library with its file and line, an evaluation of a formula of the statement, or an argument on paper,
  marked as such. A longer argument is a note under the table. A restriction of a Lean clause, or an instance of
  it, is not a further argument.
- **The solution.** A source that speaks of the solution of an initial value problem without stating its
  uniqueness takes it for granted, and Lean states its conclusions for a solution that it gives. The row is
  "Same, different form" when uniqueness in the class of the Lean statement is a clause of the theorem, a theorem
  of the library, or follows by an argument on paper that the row gives. It is "Less in Lean" when no such
  argument is at hand for that class.
- **Omissions of a statement.** A claim of the source of which the Lean theorem states a part or a special case
  is "Less in Lean", also when another theorem of the library proves the claim in full. The row names that
  theorem: the omission is one of the statement, not of the library.

## What the script checks

`python3 scripts/statement_sheets.py --data` runs the checks and stops, without pandoc or LuaLaTeX:

- every declaration of `lean` is in its file at its line, and has the same text, under the same `variable`
  commands, in the file of `proved`;
- every Lean quote starts on its line;
- every line number that a reason, a note, a heading, a scope or a verdict names has its entry in `cited`, every
  entry is named, and its text starts on its line; every Lean file that these texts name by its path exists;
- every `paper`, of a row or of its `also`, is part of its passage;
- every passage is on its pages: the words between two formulas are looked up in the text layer of the PDF, and
  the PDF has the pinned `sha256`;
- every theorem with `axioms: true` has a line in `axioms.txt` that ends with
  `[propext, Classical.choice, Quot.sound]`.

The formulas of a passage are compared with the PDF by eye. The script cannot check them, and it cannot check a
grade.

## Changing the data

After a change to a Lean file that a sheet quotes, the script names the quote that moved and the line where it now
starts. `python3 scripts/statement_sheets.py --relocate` writes the new lines into the level files for us: the
`line` of every declaration, quote and `cited` entry whose text is still in its file, and the numbers in the
reasons and notes that name a cited line. It prints each change. It stops at a text that is gone, and at a text
that is in its file twice when no line before it in the same file has moved. With `--data` it stops after the
changes, and without it goes on to write the PDFs.

After a build that changes the axioms, paste the output of the two commands into `axioms.txt`. Then run
`python3 scripts/statement_sheets.py` to write the PDFs again, in `literature/sheets/` and in `docs/sheets/`.
