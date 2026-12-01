/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries052
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries053
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries054
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests045

/-!
# The rows 424 to 431 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `424` to `431` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0424` to `test0431` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests053_spec` (one example): `rowTest j` passes for the rows `424` to `431`.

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

/-- The test of the row `424` passes on the stored numbers of the rows `423`, `424`, `425`:
the guard and the second differences. -/
theorem test0424 : innerTest entries0423 entries0424 entries0425 = true := by
  cega

/-- The test of the row `425` passes on the stored numbers of the rows `424`, `425`, `426`:
the guard and the second differences. -/
theorem test0425 : innerTest entries0424 entries0425 entries0426 = true := by
  cega

/-- The test of the row `426` passes on the stored numbers of the rows `425`, `426`, `427`:
the guard and the second differences. -/
theorem test0426 : innerTest entries0425 entries0426 entries0427 = true := by
  cega

/-- The test of the row `427` passes on the stored numbers of the rows `426`, `427`, `428`:
the guard and the second differences. -/
theorem test0427 : innerTest entries0426 entries0427 entries0428 = true := by
  cega

/-- The test of the row `428` passes on the stored numbers of the rows `427`, `428`, `429`:
the guard and the second differences. -/
theorem test0428 : innerTest entries0427 entries0428 entries0429 = true := by
  cega

/-- The test of the row `429` passes on the stored numbers of the rows `428`, `429`, `430`:
the guard and the second differences. -/
theorem test0429 : innerTest entries0428 entries0429 entries0430 = true := by
  cega

/-- The test of the row `430` passes on the stored numbers of the rows `429`, `430`, `431`:
the guard and the second differences. -/
theorem test0430 : innerTest entries0429 entries0430 entries0431 = true := by
  cega

/-- The test of the row `431` passes on the stored numbers of the rows `430`, `431`, `432`:
the guard and the second differences. -/
theorem test0431 : innerTest entries0430 entries0431 entries0432 = true := by
  cega

/-- The test `rowTest j` passes for `424 ≤ j ≤ 431`. -/
theorem tests053_spec (j : ℕ) (ha : 424 ≤ j) (hb : j ≤ 431) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0423_eq
      entries0424_eq entries0425_eq test0424
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0424_eq
      entries0425_eq entries0426_eq test0425
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0425_eq
      entries0426_eq entries0427_eq test0426
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0426_eq
      entries0427_eq entries0428_eq test0427
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0427_eq
      entries0428_eq entries0429_eq test0428
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0428_eq
      entries0429_eq entries0430_eq test0429
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0429_eq
      entries0430_eq entries0431_eq test0430
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0430_eq
      entries0431_eq entries0432_eq test0431

end NavierStokes.Nonuniqueness.Exact.November.Strain
