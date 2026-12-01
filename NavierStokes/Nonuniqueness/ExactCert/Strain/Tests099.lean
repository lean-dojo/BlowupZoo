/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries098
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries099
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries100
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests091

/-!
# The rows 792 to 799 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `792` to `799` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0792` to `test0799` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests099_spec` (one example): `rowTest j` passes for the rows `792` to `799`.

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

/-- The test of the row `792` passes on the stored numbers of the rows `791`, `792`, `793`:
the guard and the second differences. -/
theorem test0792 : innerTest entries0791 entries0792 entries0793 = true := by
  cega

/-- The test of the row `793` passes on the stored numbers of the rows `792`, `793`, `794`:
the guard and the second differences. -/
theorem test0793 : innerTest entries0792 entries0793 entries0794 = true := by
  cega

/-- The test of the row `794` passes on the stored numbers of the rows `793`, `794`, `795`:
the guard and the second differences. -/
theorem test0794 : innerTest entries0793 entries0794 entries0795 = true := by
  cega

/-- The test of the row `795` passes on the stored numbers of the rows `794`, `795`, `796`:
the guard and the second differences. -/
theorem test0795 : innerTest entries0794 entries0795 entries0796 = true := by
  cega

/-- The test of the row `796` passes on the stored numbers of the rows `795`, `796`, `797`:
the guard and the second differences. -/
theorem test0796 : innerTest entries0795 entries0796 entries0797 = true := by
  cega

/-- The test of the row `797` passes on the stored numbers of the rows `796`, `797`, `798`:
the guard and the second differences. -/
theorem test0797 : innerTest entries0796 entries0797 entries0798 = true := by
  cega

/-- The test of the row `798` passes on the stored numbers of the rows `797`, `798`, `799`:
the guard and the second differences. -/
theorem test0798 : innerTest entries0797 entries0798 entries0799 = true := by
  cega

/-- The test of the row `799` passes on the stored numbers of the rows `798`, `799`, `800`:
the guard and the second differences. -/
theorem test0799 : innerTest entries0798 entries0799 entries0800 = true := by
  cega

/-- The test `rowTest j` passes for `792 ≤ j ≤ 799`. -/
theorem tests099_spec (j : ℕ) (ha : 792 ≤ j) (hb : j ≤ 799) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0791_eq
      entries0792_eq entries0793_eq test0792
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0792_eq
      entries0793_eq entries0794_eq test0793
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0793_eq
      entries0794_eq entries0795_eq test0794
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0794_eq
      entries0795_eq entries0796_eq test0795
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0795_eq
      entries0796_eq entries0797_eq test0796
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0796_eq
      entries0797_eq entries0798_eq test0797
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0797_eq
      entries0798_eq entries0799_eq test0798
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0798_eq
      entries0799_eq entries0800_eq test0799

end NavierStokes.Nonuniqueness.Exact.November.Strain
