/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries074
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries075
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries076
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests067

/-!
# The rows 600 to 607 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `600` to `607` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0600` to `test0607` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests075_spec` (one example): `rowTest j` passes for the rows `600` to `607`.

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

/-- The test of the row `600` passes on the stored numbers of the rows `599`, `600`, `601`:
the guard and the second differences. -/
theorem test0600 : innerTest entries0599 entries0600 entries0601 = true := by
  cega

/-- The test of the row `601` passes on the stored numbers of the rows `600`, `601`, `602`:
the guard and the second differences. -/
theorem test0601 : innerTest entries0600 entries0601 entries0602 = true := by
  cega

/-- The test of the row `602` passes on the stored numbers of the rows `601`, `602`, `603`:
the guard and the second differences. -/
theorem test0602 : innerTest entries0601 entries0602 entries0603 = true := by
  cega

/-- The test of the row `603` passes on the stored numbers of the rows `602`, `603`, `604`:
the guard and the second differences. -/
theorem test0603 : innerTest entries0602 entries0603 entries0604 = true := by
  cega

/-- The test of the row `604` passes on the stored numbers of the rows `603`, `604`, `605`:
the guard and the second differences. -/
theorem test0604 : innerTest entries0603 entries0604 entries0605 = true := by
  cega

/-- The test of the row `605` passes on the stored numbers of the rows `604`, `605`, `606`:
the guard and the second differences. -/
theorem test0605 : innerTest entries0604 entries0605 entries0606 = true := by
  cega

/-- The test of the row `606` passes on the stored numbers of the rows `605`, `606`, `607`:
the guard and the second differences. -/
theorem test0606 : innerTest entries0605 entries0606 entries0607 = true := by
  cega

/-- The test of the row `607` passes on the stored numbers of the rows `606`, `607`, `608`:
the guard and the second differences. -/
theorem test0607 : innerTest entries0606 entries0607 entries0608 = true := by
  cega

/-- The test `rowTest j` passes for `600 ≤ j ≤ 607`. -/
theorem tests075_spec (j : ℕ) (ha : 600 ≤ j) (hb : j ≤ 607) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0599_eq
      entries0600_eq entries0601_eq test0600
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0600_eq
      entries0601_eq entries0602_eq test0601
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0601_eq
      entries0602_eq entries0603_eq test0602
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0602_eq
      entries0603_eq entries0604_eq test0603
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0603_eq
      entries0604_eq entries0605_eq test0604
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0604_eq
      entries0605_eq entries0606_eq test0605
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0605_eq
      entries0606_eq entries0607_eq test0606
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0606_eq
      entries0607_eq entries0608_eq test0607

end NavierStokes.Nonuniqueness.Exact.November.Strain
