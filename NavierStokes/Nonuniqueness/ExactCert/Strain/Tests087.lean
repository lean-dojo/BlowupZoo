/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries086
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries087
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries088
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests079

/-!
# The rows 696 to 703 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `696` to `703` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0696` to `test0703` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests087_spec` (one example): `rowTest j` passes for the rows `696` to `703`.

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

/-- The test of the row `696` passes on the stored numbers of the rows `695`, `696`, `697`:
the guard and the second differences. -/
theorem test0696 : innerTest entries0695 entries0696 entries0697 = true := by
  cega

/-- The test of the row `697` passes on the stored numbers of the rows `696`, `697`, `698`:
the guard and the second differences. -/
theorem test0697 : innerTest entries0696 entries0697 entries0698 = true := by
  cega

/-- The test of the row `698` passes on the stored numbers of the rows `697`, `698`, `699`:
the guard and the second differences. -/
theorem test0698 : innerTest entries0697 entries0698 entries0699 = true := by
  cega

/-- The test of the row `699` passes on the stored numbers of the rows `698`, `699`, `700`:
the guard and the second differences. -/
theorem test0699 : innerTest entries0698 entries0699 entries0700 = true := by
  cega

/-- The test of the row `700` passes on the stored numbers of the rows `699`, `700`, `701`:
the guard and the second differences. -/
theorem test0700 : innerTest entries0699 entries0700 entries0701 = true := by
  cega

/-- The test of the row `701` passes on the stored numbers of the rows `700`, `701`, `702`:
the guard and the second differences. -/
theorem test0701 : innerTest entries0700 entries0701 entries0702 = true := by
  cega

/-- The test of the row `702` passes on the stored numbers of the rows `701`, `702`, `703`:
the guard and the second differences. -/
theorem test0702 : innerTest entries0701 entries0702 entries0703 = true := by
  cega

/-- The test of the row `703` passes on the stored numbers of the rows `702`, `703`, `704`:
the guard and the second differences. -/
theorem test0703 : innerTest entries0702 entries0703 entries0704 = true := by
  cega

/-- The test `rowTest j` passes for `696 ≤ j ≤ 703`. -/
theorem tests087_spec (j : ℕ) (ha : 696 ≤ j) (hb : j ≤ 703) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0695_eq
      entries0696_eq entries0697_eq test0696
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0696_eq
      entries0697_eq entries0698_eq test0697
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0697_eq
      entries0698_eq entries0699_eq test0698
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0698_eq
      entries0699_eq entries0700_eq test0699
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0699_eq
      entries0700_eq entries0701_eq test0700
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0700_eq
      entries0701_eq entries0702_eq test0701
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0701_eq
      entries0702_eq entries0703_eq test0702
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0702_eq
      entries0703_eq entries0704_eq test0703

end NavierStokes.Nonuniqueness.Exact.November.Strain
