/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries095
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries096
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries097
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests088

/-!
# The rows 768 to 775 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `768` to `775` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0768` to `test0775` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests096_spec` (one example): `rowTest j` passes for the rows `768` to `775`.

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

/-- The test of the row `768` passes on the stored numbers of the rows `767`, `768`, `769`:
the guard and the second differences. -/
theorem test0768 : innerTest entries0767 entries0768 entries0769 = true := by
  cega

/-- The test of the row `769` passes on the stored numbers of the rows `768`, `769`, `770`:
the guard and the second differences. -/
theorem test0769 : innerTest entries0768 entries0769 entries0770 = true := by
  cega

/-- The test of the row `770` passes on the stored numbers of the rows `769`, `770`, `771`:
the guard and the second differences. -/
theorem test0770 : innerTest entries0769 entries0770 entries0771 = true := by
  cega

/-- The test of the row `771` passes on the stored numbers of the rows `770`, `771`, `772`:
the guard and the second differences. -/
theorem test0771 : innerTest entries0770 entries0771 entries0772 = true := by
  cega

/-- The test of the row `772` passes on the stored numbers of the rows `771`, `772`, `773`:
the guard and the second differences. -/
theorem test0772 : innerTest entries0771 entries0772 entries0773 = true := by
  cega

/-- The test of the row `773` passes on the stored numbers of the rows `772`, `773`, `774`:
the guard and the second differences. -/
theorem test0773 : innerTest entries0772 entries0773 entries0774 = true := by
  cega

/-- The test of the row `774` passes on the stored numbers of the rows `773`, `774`, `775`:
the guard and the second differences. -/
theorem test0774 : innerTest entries0773 entries0774 entries0775 = true := by
  cega

/-- The test of the row `775` passes on the stored numbers of the rows `774`, `775`, `776`:
the guard and the second differences. -/
theorem test0775 : innerTest entries0774 entries0775 entries0776 = true := by
  cega

/-- The test `rowTest j` passes for `768 ≤ j ≤ 775`. -/
theorem tests096_spec (j : ℕ) (ha : 768 ≤ j) (hb : j ≤ 775) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0767_eq
      entries0768_eq entries0769_eq test0768
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0768_eq
      entries0769_eq entries0770_eq test0769
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0769_eq
      entries0770_eq entries0771_eq test0770
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0770_eq
      entries0771_eq entries0772_eq test0771
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0771_eq
      entries0772_eq entries0773_eq test0772
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0772_eq
      entries0773_eq entries0774_eq test0773
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0773_eq
      entries0774_eq entries0775_eq test0774
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0774_eq
      entries0775_eq entries0776_eq test0775

end NavierStokes.Nonuniqueness.Exact.November.Strain
