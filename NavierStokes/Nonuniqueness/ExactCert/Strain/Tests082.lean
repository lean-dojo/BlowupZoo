/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries081
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries082
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries083
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests074

/-!
# The rows 656 to 663 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `656` to `663` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0656` to `test0663` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests082_spec` (one example): `rowTest j` passes for the rows `656` to `663`.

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

/-- The test of the row `656` passes on the stored numbers of the rows `655`, `656`, `657`:
the guard and the second differences. -/
theorem test0656 : innerTest entries0655 entries0656 entries0657 = true := by
  cega

/-- The test of the row `657` passes on the stored numbers of the rows `656`, `657`, `658`:
the guard and the second differences. -/
theorem test0657 : innerTest entries0656 entries0657 entries0658 = true := by
  cega

/-- The test of the row `658` passes on the stored numbers of the rows `657`, `658`, `659`:
the guard and the second differences. -/
theorem test0658 : innerTest entries0657 entries0658 entries0659 = true := by
  cega

/-- The test of the row `659` passes on the stored numbers of the rows `658`, `659`, `660`:
the guard and the second differences. -/
theorem test0659 : innerTest entries0658 entries0659 entries0660 = true := by
  cega

/-- The test of the row `660` passes on the stored numbers of the rows `659`, `660`, `661`:
the guard and the second differences. -/
theorem test0660 : innerTest entries0659 entries0660 entries0661 = true := by
  cega

/-- The test of the row `661` passes on the stored numbers of the rows `660`, `661`, `662`:
the guard and the second differences. -/
theorem test0661 : innerTest entries0660 entries0661 entries0662 = true := by
  cega

/-- The test of the row `662` passes on the stored numbers of the rows `661`, `662`, `663`:
the guard and the second differences. -/
theorem test0662 : innerTest entries0661 entries0662 entries0663 = true := by
  cega

/-- The test of the row `663` passes on the stored numbers of the rows `662`, `663`, `664`:
the guard and the second differences. -/
theorem test0663 : innerTest entries0662 entries0663 entries0664 = true := by
  cega

/-- The test `rowTest j` passes for `656 ≤ j ≤ 663`. -/
theorem tests082_spec (j : ℕ) (ha : 656 ≤ j) (hb : j ≤ 663) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0655_eq
      entries0656_eq entries0657_eq test0656
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0656_eq
      entries0657_eq entries0658_eq test0657
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0657_eq
      entries0658_eq entries0659_eq test0658
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0658_eq
      entries0659_eq entries0660_eq test0659
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0659_eq
      entries0660_eq entries0661_eq test0660
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0660_eq
      entries0661_eq entries0662_eq test0661
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0661_eq
      entries0662_eq entries0663_eq test0662
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0662_eq
      entries0663_eq entries0664_eq test0663

end NavierStokes.Nonuniqueness.Exact.November.Strain
