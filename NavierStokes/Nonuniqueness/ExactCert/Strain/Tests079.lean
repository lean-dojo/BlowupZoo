/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries078
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries079
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries080
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests071

/-!
# The rows 632 to 639 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `632` to `639` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0632` to `test0639` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests079_spec` (one example): `rowTest j` passes for the rows `632` to `639`.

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

/-- The test of the row `632` passes on the stored numbers of the rows `631`, `632`, `633`:
the guard and the second differences. -/
theorem test0632 : innerTest entries0631 entries0632 entries0633 = true := by
  cega

/-- The test of the row `633` passes on the stored numbers of the rows `632`, `633`, `634`:
the guard and the second differences. -/
theorem test0633 : innerTest entries0632 entries0633 entries0634 = true := by
  cega

/-- The test of the row `634` passes on the stored numbers of the rows `633`, `634`, `635`:
the guard and the second differences. -/
theorem test0634 : innerTest entries0633 entries0634 entries0635 = true := by
  cega

/-- The test of the row `635` passes on the stored numbers of the rows `634`, `635`, `636`:
the guard and the second differences. -/
theorem test0635 : innerTest entries0634 entries0635 entries0636 = true := by
  cega

/-- The test of the row `636` passes on the stored numbers of the rows `635`, `636`, `637`:
the guard and the second differences. -/
theorem test0636 : innerTest entries0635 entries0636 entries0637 = true := by
  cega

/-- The test of the row `637` passes on the stored numbers of the rows `636`, `637`, `638`:
the guard and the second differences. -/
theorem test0637 : innerTest entries0636 entries0637 entries0638 = true := by
  cega

/-- The test of the row `638` passes on the stored numbers of the rows `637`, `638`, `639`:
the guard and the second differences. -/
theorem test0638 : innerTest entries0637 entries0638 entries0639 = true := by
  cega

/-- The test of the row `639` passes on the stored numbers of the rows `638`, `639`, `640`:
the guard and the second differences. -/
theorem test0639 : innerTest entries0638 entries0639 entries0640 = true := by
  cega

/-- The test `rowTest j` passes for `632 ≤ j ≤ 639`. -/
theorem tests079_spec (j : ℕ) (ha : 632 ≤ j) (hb : j ≤ 639) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0631_eq
      entries0632_eq entries0633_eq test0632
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0632_eq
      entries0633_eq entries0634_eq test0633
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0633_eq
      entries0634_eq entries0635_eq test0634
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0634_eq
      entries0635_eq entries0636_eq test0635
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0635_eq
      entries0636_eq entries0637_eq test0636
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0636_eq
      entries0637_eq entries0638_eq test0637
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0637_eq
      entries0638_eq entries0639_eq test0638
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0638_eq
      entries0639_eq entries0640_eq test0639

end NavierStokes.Nonuniqueness.Exact.November.Strain
