/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries067
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries068
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries069
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests060

/-!
# The rows 544 to 551 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `544` to `551` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0544` to `test0551` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests068_spec` (one example): `rowTest j` passes for the rows `544` to `551`.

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

/-- The test of the row `544` passes on the stored numbers of the rows `543`, `544`, `545`:
the guard and the second differences. -/
theorem test0544 : innerTest entries0543 entries0544 entries0545 = true := by
  cega

/-- The test of the row `545` passes on the stored numbers of the rows `544`, `545`, `546`:
the guard and the second differences. -/
theorem test0545 : innerTest entries0544 entries0545 entries0546 = true := by
  cega

/-- The test of the row `546` passes on the stored numbers of the rows `545`, `546`, `547`:
the guard and the second differences. -/
theorem test0546 : innerTest entries0545 entries0546 entries0547 = true := by
  cega

/-- The test of the row `547` passes on the stored numbers of the rows `546`, `547`, `548`:
the guard and the second differences. -/
theorem test0547 : innerTest entries0546 entries0547 entries0548 = true := by
  cega

/-- The test of the row `548` passes on the stored numbers of the rows `547`, `548`, `549`:
the guard and the second differences. -/
theorem test0548 : innerTest entries0547 entries0548 entries0549 = true := by
  cega

/-- The test of the row `549` passes on the stored numbers of the rows `548`, `549`, `550`:
the guard and the second differences. -/
theorem test0549 : innerTest entries0548 entries0549 entries0550 = true := by
  cega

/-- The test of the row `550` passes on the stored numbers of the rows `549`, `550`, `551`:
the guard and the second differences. -/
theorem test0550 : innerTest entries0549 entries0550 entries0551 = true := by
  cega

/-- The test of the row `551` passes on the stored numbers of the rows `550`, `551`, `552`:
the guard and the second differences. -/
theorem test0551 : innerTest entries0550 entries0551 entries0552 = true := by
  cega

/-- The test `rowTest j` passes for `544 ≤ j ≤ 551`. -/
theorem tests068_spec (j : ℕ) (ha : 544 ≤ j) (hb : j ≤ 551) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0543_eq
      entries0544_eq entries0545_eq test0544
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0544_eq
      entries0545_eq entries0546_eq test0545
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0545_eq
      entries0546_eq entries0547_eq test0546
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0546_eq
      entries0547_eq entries0548_eq test0547
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0547_eq
      entries0548_eq entries0549_eq test0548
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0548_eq
      entries0549_eq entries0550_eq test0549
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0549_eq
      entries0550_eq entries0551_eq test0550
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0550_eq
      entries0551_eq entries0552_eq test0551

end NavierStokes.Nonuniqueness.Exact.November.Strain
