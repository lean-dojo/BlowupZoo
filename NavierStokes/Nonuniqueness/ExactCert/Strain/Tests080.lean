/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries079
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries080
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries081
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests072

/-!
# The rows 640 to 647 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `640` to `647` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0640` to `test0647` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests080_spec` (one example): `rowTest j` passes for the rows `640` to `647`.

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

/-- The test of the row `640` passes on the stored numbers of the rows `639`, `640`, `641`:
the guard and the second differences. -/
theorem test0640 : innerTest entries0639 entries0640 entries0641 = true := by
  cega

/-- The test of the row `641` passes on the stored numbers of the rows `640`, `641`, `642`:
the guard and the second differences. -/
theorem test0641 : innerTest entries0640 entries0641 entries0642 = true := by
  cega

/-- The test of the row `642` passes on the stored numbers of the rows `641`, `642`, `643`:
the guard and the second differences. -/
theorem test0642 : innerTest entries0641 entries0642 entries0643 = true := by
  cega

/-- The test of the row `643` passes on the stored numbers of the rows `642`, `643`, `644`:
the guard and the second differences. -/
theorem test0643 : innerTest entries0642 entries0643 entries0644 = true := by
  cega

/-- The test of the row `644` passes on the stored numbers of the rows `643`, `644`, `645`:
the guard and the second differences. -/
theorem test0644 : innerTest entries0643 entries0644 entries0645 = true := by
  cega

/-- The test of the row `645` passes on the stored numbers of the rows `644`, `645`, `646`:
the guard and the second differences. -/
theorem test0645 : innerTest entries0644 entries0645 entries0646 = true := by
  cega

/-- The test of the row `646` passes on the stored numbers of the rows `645`, `646`, `647`:
the guard and the second differences. -/
theorem test0646 : innerTest entries0645 entries0646 entries0647 = true := by
  cega

/-- The test of the row `647` passes on the stored numbers of the rows `646`, `647`, `648`:
the guard and the second differences. -/
theorem test0647 : innerTest entries0646 entries0647 entries0648 = true := by
  cega

/-- The test `rowTest j` passes for `640 ≤ j ≤ 647`. -/
theorem tests080_spec (j : ℕ) (ha : 640 ≤ j) (hb : j ≤ 647) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0639_eq
      entries0640_eq entries0641_eq test0640
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0640_eq
      entries0641_eq entries0642_eq test0641
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0641_eq
      entries0642_eq entries0643_eq test0642
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0642_eq
      entries0643_eq entries0644_eq test0643
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0643_eq
      entries0644_eq entries0645_eq test0644
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0644_eq
      entries0645_eq entries0646_eq test0645
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0645_eq
      entries0646_eq entries0647_eq test0646
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0646_eq
      entries0647_eq entries0648_eq test0647

end NavierStokes.Nonuniqueness.Exact.November.Strain
