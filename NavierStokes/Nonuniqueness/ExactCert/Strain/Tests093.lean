/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries092
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries093
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries094
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests085

/-!
# The rows 744 to 751 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `744` to `751` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0744` to `test0751` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests093_spec` (one example): `rowTest j` passes for the rows `744` to `751`.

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

/-- The test of the row `744` passes on the stored numbers of the rows `743`, `744`, `745`:
the guard and the second differences. -/
theorem test0744 : innerTest entries0743 entries0744 entries0745 = true := by
  cega

/-- The test of the row `745` passes on the stored numbers of the rows `744`, `745`, `746`:
the guard and the second differences. -/
theorem test0745 : innerTest entries0744 entries0745 entries0746 = true := by
  cega

/-- The test of the row `746` passes on the stored numbers of the rows `745`, `746`, `747`:
the guard and the second differences. -/
theorem test0746 : innerTest entries0745 entries0746 entries0747 = true := by
  cega

/-- The test of the row `747` passes on the stored numbers of the rows `746`, `747`, `748`:
the guard and the second differences. -/
theorem test0747 : innerTest entries0746 entries0747 entries0748 = true := by
  cega

/-- The test of the row `748` passes on the stored numbers of the rows `747`, `748`, `749`:
the guard and the second differences. -/
theorem test0748 : innerTest entries0747 entries0748 entries0749 = true := by
  cega

/-- The test of the row `749` passes on the stored numbers of the rows `748`, `749`, `750`:
the guard and the second differences. -/
theorem test0749 : innerTest entries0748 entries0749 entries0750 = true := by
  cega

/-- The test of the row `750` passes on the stored numbers of the rows `749`, `750`, `751`:
the guard and the second differences. -/
theorem test0750 : innerTest entries0749 entries0750 entries0751 = true := by
  cega

/-- The test of the row `751` passes on the stored numbers of the rows `750`, `751`, `752`:
the guard and the second differences. -/
theorem test0751 : innerTest entries0750 entries0751 entries0752 = true := by
  cega

/-- The test `rowTest j` passes for `744 ≤ j ≤ 751`. -/
theorem tests093_spec (j : ℕ) (ha : 744 ≤ j) (hb : j ≤ 751) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0743_eq
      entries0744_eq entries0745_eq test0744
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0744_eq
      entries0745_eq entries0746_eq test0745
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0745_eq
      entries0746_eq entries0747_eq test0746
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0746_eq
      entries0747_eq entries0748_eq test0747
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0747_eq
      entries0748_eq entries0749_eq test0748
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0748_eq
      entries0749_eq entries0750_eq test0749
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0749_eq
      entries0750_eq entries0751_eq test0750
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0750_eq
      entries0751_eq entries0752_eq test0751

end NavierStokes.Nonuniqueness.Exact.November.Strain
