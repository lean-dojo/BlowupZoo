/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries028
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries029
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries030
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests021

/-!
# The rows 232 to 239 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `232` to `239` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0232` to `test0239` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests029_spec` (one example): `rowTest j` passes for the rows `232` to `239`.

## Relations

The tests are `innerTest` and `outerTest` of `Strain/Nodes.lean`, and the stored numbers are
those of the `Entries` modules. `Rows.lean` joins the rows.

## What stays open

Nothing beyond the tests.

Written by `Computation/Exact/generate-strain-rows.py`; do not edit.
-/

@[expose] public section

-- The kernel checks the declarations one after the other, so that it releases its work on a row
-- before the next row.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

/-- The test of the row `232` passes on the stored numbers of the rows `231`, `232`, `233`:
the guard and the second differences. -/
theorem test0232 : innerTest entries0231 entries0232 entries0233 = true := by
  cega

/-- The test of the row `233` passes on the stored numbers of the rows `232`, `233`, `234`:
the guard and the second differences. -/
theorem test0233 : innerTest entries0232 entries0233 entries0234 = true := by
  cega

/-- The test of the row `234` passes on the stored numbers of the rows `233`, `234`, `235`:
the guard and the second differences. -/
theorem test0234 : innerTest entries0233 entries0234 entries0235 = true := by
  cega

/-- The test of the row `235` passes on the stored numbers of the rows `234`, `235`, `236`:
the guard and the second differences. -/
theorem test0235 : innerTest entries0234 entries0235 entries0236 = true := by
  cega

/-- The test of the row `236` passes on the stored numbers of the rows `235`, `236`, `237`:
the guard and the second differences. -/
theorem test0236 : innerTest entries0235 entries0236 entries0237 = true := by
  cega

/-- The test of the row `237` passes on the stored numbers of the rows `236`, `237`, `238`:
the guard and the second differences. -/
theorem test0237 : innerTest entries0236 entries0237 entries0238 = true := by
  cega

/-- The test of the row `238` passes on the stored numbers of the rows `237`, `238`, `239`:
the guard and the second differences. -/
theorem test0238 : innerTest entries0237 entries0238 entries0239 = true := by
  cega

/-- The test of the row `239` passes on the stored numbers of the rows `238`, `239`, `240`:
the guard and the second differences. -/
theorem test0239 : innerTest entries0238 entries0239 entries0240 = true := by
  cega

/-- The test `rowTest j` passes for `232 ≤ j ≤ 239`. -/
theorem tests029_spec (j : ℕ) (ha : 232 ≤ j) (hb : j ≤ 239) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0231_eq
      entries0232_eq entries0233_eq test0232
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0232_eq
      entries0233_eq entries0234_eq test0233
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0233_eq
      entries0234_eq entries0235_eq test0234
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0234_eq
      entries0235_eq entries0236_eq test0235
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0235_eq
      entries0236_eq entries0237_eq test0236
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0236_eq
      entries0237_eq entries0238_eq test0237
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0237_eq
      entries0238_eq entries0239_eq test0238
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0238_eq
      entries0239_eq entries0240_eq test0239

end NavierStokes.Nonuniqueness.Exact.November.Strain
