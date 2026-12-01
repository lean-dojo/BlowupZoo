/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries099
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries100
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries101
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests092

/-!
# The rows 800 to 807 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `800` to `807` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0800` to `test0807` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests100_spec` (one example): `rowTest j` passes for the rows `800` to `807`.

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

/-- The test of the row `800` passes on the stored numbers of the rows `799`, `800`, `801`:
the guard and the second differences. -/
theorem test0800 : innerTest entries0799 entries0800 entries0801 = true := by
  cega

/-- The test of the row `801` passes on the stored numbers of the rows `800`, `801`, `802`:
the guard and the second differences. -/
theorem test0801 : innerTest entries0800 entries0801 entries0802 = true := by
  cega

/-- The test of the row `802` passes on the stored numbers of the rows `801`, `802`, `803`:
the guard and the second differences. -/
theorem test0802 : innerTest entries0801 entries0802 entries0803 = true := by
  cega

/-- The test of the row `803` passes on the stored numbers of the rows `802`, `803`, `804`:
the guard and the second differences. -/
theorem test0803 : innerTest entries0802 entries0803 entries0804 = true := by
  cega

/-- The test of the row `804` passes on the stored numbers of the rows `803`, `804`, `805`:
the guard and the second differences. -/
theorem test0804 : innerTest entries0803 entries0804 entries0805 = true := by
  cega

/-- The test of the row `805` passes on the stored numbers of the rows `804`, `805`, `806`:
the guard and the second differences. -/
theorem test0805 : innerTest entries0804 entries0805 entries0806 = true := by
  cega

/-- The test of the row `806` passes on the stored numbers of the rows `805`, `806`, `807`:
the guard and the second differences. -/
theorem test0806 : innerTest entries0805 entries0806 entries0807 = true := by
  cega

/-- The test of the row `807` passes on the stored numbers of the rows `806`, `807`, `808`:
the guard and the second differences. -/
theorem test0807 : innerTest entries0806 entries0807 entries0808 = true := by
  cega

/-- The test `rowTest j` passes for `800 ≤ j ≤ 807`. -/
theorem tests100_spec (j : ℕ) (ha : 800 ≤ j) (hb : j ≤ 807) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0799_eq
      entries0800_eq entries0801_eq test0800
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0800_eq
      entries0801_eq entries0802_eq test0801
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0801_eq
      entries0802_eq entries0803_eq test0802
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0802_eq
      entries0803_eq entries0804_eq test0803
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0803_eq
      entries0804_eq entries0805_eq test0804
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0804_eq
      entries0805_eq entries0806_eq test0805
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0805_eq
      entries0806_eq entries0807_eq test0806
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0806_eq
      entries0807_eq entries0808_eq test0807

end NavierStokes.Nonuniqueness.Exact.November.Strain
