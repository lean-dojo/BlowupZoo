/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries065
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries066
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries067
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests058

/-!
# The rows 528 to 535 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `528` to `535` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0528` to `test0535` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests066_spec` (one example): `rowTest j` passes for the rows `528` to `535`.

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

/-- The test of the row `528` passes on the stored numbers of the rows `527`, `528`, `529`:
the guard and the second differences. -/
theorem test0528 : innerTest entries0527 entries0528 entries0529 = true := by
  cega

/-- The test of the row `529` passes on the stored numbers of the rows `528`, `529`, `530`:
the guard and the second differences. -/
theorem test0529 : innerTest entries0528 entries0529 entries0530 = true := by
  cega

/-- The test of the row `530` passes on the stored numbers of the rows `529`, `530`, `531`:
the guard and the second differences. -/
theorem test0530 : innerTest entries0529 entries0530 entries0531 = true := by
  cega

/-- The test of the row `531` passes on the stored numbers of the rows `530`, `531`, `532`:
the guard and the second differences. -/
theorem test0531 : innerTest entries0530 entries0531 entries0532 = true := by
  cega

/-- The test of the row `532` passes on the stored numbers of the rows `531`, `532`, `533`:
the guard and the second differences. -/
theorem test0532 : innerTest entries0531 entries0532 entries0533 = true := by
  cega

/-- The test of the row `533` passes on the stored numbers of the rows `532`, `533`, `534`:
the guard and the second differences. -/
theorem test0533 : innerTest entries0532 entries0533 entries0534 = true := by
  cega

/-- The test of the row `534` passes on the stored numbers of the rows `533`, `534`, `535`:
the guard and the second differences. -/
theorem test0534 : innerTest entries0533 entries0534 entries0535 = true := by
  cega

/-- The test of the row `535` passes on the stored numbers of the rows `534`, `535`, `536`:
the guard and the second differences. -/
theorem test0535 : innerTest entries0534 entries0535 entries0536 = true := by
  cega

/-- The test `rowTest j` passes for `528 ≤ j ≤ 535`. -/
theorem tests066_spec (j : ℕ) (ha : 528 ≤ j) (hb : j ≤ 535) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0527_eq
      entries0528_eq entries0529_eq test0528
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0528_eq
      entries0529_eq entries0530_eq test0529
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0529_eq
      entries0530_eq entries0531_eq test0530
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0530_eq
      entries0531_eq entries0532_eq test0531
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0531_eq
      entries0532_eq entries0533_eq test0532
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0532_eq
      entries0533_eq entries0534_eq test0533
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0533_eq
      entries0534_eq entries0535_eq test0534
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0534_eq
      entries0535_eq entries0536_eq test0535

end NavierStokes.Nonuniqueness.Exact.November.Strain
