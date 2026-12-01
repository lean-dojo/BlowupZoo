/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries080
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries081
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries082
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests073

/-!
# The rows 648 to 655 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `648` to `655` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0648` to `test0655` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests081_spec` (one example): `rowTest j` passes for the rows `648` to `655`.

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

/-- The test of the row `648` passes on the stored numbers of the rows `647`, `648`, `649`:
the guard and the second differences. -/
theorem test0648 : innerTest entries0647 entries0648 entries0649 = true := by
  cega

/-- The test of the row `649` passes on the stored numbers of the rows `648`, `649`, `650`:
the guard and the second differences. -/
theorem test0649 : innerTest entries0648 entries0649 entries0650 = true := by
  cega

/-- The test of the row `650` passes on the stored numbers of the rows `649`, `650`, `651`:
the guard and the second differences. -/
theorem test0650 : innerTest entries0649 entries0650 entries0651 = true := by
  cega

/-- The test of the row `651` passes on the stored numbers of the rows `650`, `651`, `652`:
the guard and the second differences. -/
theorem test0651 : innerTest entries0650 entries0651 entries0652 = true := by
  cega

/-- The test of the row `652` passes on the stored numbers of the rows `651`, `652`, `653`:
the guard and the second differences. -/
theorem test0652 : innerTest entries0651 entries0652 entries0653 = true := by
  cega

/-- The test of the row `653` passes on the stored numbers of the rows `652`, `653`, `654`:
the guard and the second differences. -/
theorem test0653 : innerTest entries0652 entries0653 entries0654 = true := by
  cega

/-- The test of the row `654` passes on the stored numbers of the rows `653`, `654`, `655`:
the guard and the second differences. -/
theorem test0654 : innerTest entries0653 entries0654 entries0655 = true := by
  cega

/-- The test of the row `655` passes on the stored numbers of the rows `654`, `655`, `656`:
the guard and the second differences. -/
theorem test0655 : innerTest entries0654 entries0655 entries0656 = true := by
  cega

/-- The test `rowTest j` passes for `648 ≤ j ≤ 655`. -/
theorem tests081_spec (j : ℕ) (ha : 648 ≤ j) (hb : j ≤ 655) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0647_eq
      entries0648_eq entries0649_eq test0648
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0648_eq
      entries0649_eq entries0650_eq test0649
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0649_eq
      entries0650_eq entries0651_eq test0650
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0650_eq
      entries0651_eq entries0652_eq test0651
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0651_eq
      entries0652_eq entries0653_eq test0652
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0652_eq
      entries0653_eq entries0654_eq test0653
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0653_eq
      entries0654_eq entries0655_eq test0654
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0654_eq
      entries0655_eq entries0656_eq test0655

end NavierStokes.Nonuniqueness.Exact.November.Strain
