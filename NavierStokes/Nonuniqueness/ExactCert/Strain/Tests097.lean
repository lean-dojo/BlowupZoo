/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries096
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries097
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries098
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests089

/-!
# The rows 776 to 783 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `776` to `783` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0776` to `test0783` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests097_spec` (one example): `rowTest j` passes for the rows `776` to `783`.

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

/-- The test of the row `776` passes on the stored numbers of the rows `775`, `776`, `777`:
the guard and the second differences. -/
theorem test0776 : innerTest entries0775 entries0776 entries0777 = true := by
  cega

/-- The test of the row `777` passes on the stored numbers of the rows `776`, `777`, `778`:
the guard and the second differences. -/
theorem test0777 : innerTest entries0776 entries0777 entries0778 = true := by
  cega

/-- The test of the row `778` passes on the stored numbers of the rows `777`, `778`, `779`:
the guard and the second differences. -/
theorem test0778 : innerTest entries0777 entries0778 entries0779 = true := by
  cega

/-- The test of the row `779` passes on the stored numbers of the rows `778`, `779`, `780`:
the guard and the second differences. -/
theorem test0779 : innerTest entries0778 entries0779 entries0780 = true := by
  cega

/-- The test of the row `780` passes on the stored numbers of the rows `779`, `780`, `781`:
the guard and the second differences. -/
theorem test0780 : innerTest entries0779 entries0780 entries0781 = true := by
  cega

/-- The test of the row `781` passes on the stored numbers of the rows `780`, `781`, `782`:
the guard and the second differences. -/
theorem test0781 : innerTest entries0780 entries0781 entries0782 = true := by
  cega

/-- The test of the row `782` passes on the stored numbers of the rows `781`, `782`, `783`:
the guard and the second differences. -/
theorem test0782 : innerTest entries0781 entries0782 entries0783 = true := by
  cega

/-- The test of the row `783` passes on the stored numbers of the rows `782`, `783`, `784`:
the guard and the second differences. -/
theorem test0783 : innerTest entries0782 entries0783 entries0784 = true := by
  cega

/-- The test `rowTest j` passes for `776 ≤ j ≤ 783`. -/
theorem tests097_spec (j : ℕ) (ha : 776 ≤ j) (hb : j ≤ 783) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0775_eq
      entries0776_eq entries0777_eq test0776
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0776_eq
      entries0777_eq entries0778_eq test0777
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0777_eq
      entries0778_eq entries0779_eq test0778
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0778_eq
      entries0779_eq entries0780_eq test0779
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0779_eq
      entries0780_eq entries0781_eq test0780
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0780_eq
      entries0781_eq entries0782_eq test0781
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0781_eq
      entries0782_eq entries0783_eq test0782
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0782_eq
      entries0783_eq entries0784_eq test0783

end NavierStokes.Nonuniqueness.Exact.November.Strain
