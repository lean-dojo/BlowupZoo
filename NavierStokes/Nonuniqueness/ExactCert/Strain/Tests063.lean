/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries062
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries063
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries064
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests055

/-!
# The rows 504 to 511 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `504` to `511` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0504` to `test0511` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests063_spec` (one example): `rowTest j` passes for the rows `504` to `511`.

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

/-- The test of the row `504` passes on the stored numbers of the rows `503`, `504`, `505`:
the guard and the second differences. -/
theorem test0504 : innerTest entries0503 entries0504 entries0505 = true := by
  cega

/-- The test of the row `505` passes on the stored numbers of the rows `504`, `505`, `506`:
the guard and the second differences. -/
theorem test0505 : innerTest entries0504 entries0505 entries0506 = true := by
  cega

/-- The test of the row `506` passes on the stored numbers of the rows `505`, `506`, `507`:
the guard and the second differences. -/
theorem test0506 : innerTest entries0505 entries0506 entries0507 = true := by
  cega

/-- The test of the row `507` passes on the stored numbers of the rows `506`, `507`, `508`:
the guard and the second differences. -/
theorem test0507 : innerTest entries0506 entries0507 entries0508 = true := by
  cega

/-- The test of the row `508` passes on the stored numbers of the rows `507`, `508`, `509`:
the guard and the second differences. -/
theorem test0508 : innerTest entries0507 entries0508 entries0509 = true := by
  cega

/-- The test of the row `509` passes on the stored numbers of the rows `508`, `509`, `510`:
the guard and the second differences. -/
theorem test0509 : innerTest entries0508 entries0509 entries0510 = true := by
  cega

/-- The test of the row `510` passes on the stored numbers of the rows `509`, `510`, `511`:
the guard and the second differences. -/
theorem test0510 : innerTest entries0509 entries0510 entries0511 = true := by
  cega

/-- The test of the row `511` passes on the stored numbers of the rows `510`, `511`, `512`:
the guard and the second differences. -/
theorem test0511 : innerTest entries0510 entries0511 entries0512 = true := by
  cega

/-- The test `rowTest j` passes for `504 ≤ j ≤ 511`. -/
theorem tests063_spec (j : ℕ) (ha : 504 ≤ j) (hb : j ≤ 511) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0503_eq
      entries0504_eq entries0505_eq test0504
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0504_eq
      entries0505_eq entries0506_eq test0505
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0505_eq
      entries0506_eq entries0507_eq test0506
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0506_eq
      entries0507_eq entries0508_eq test0507
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0507_eq
      entries0508_eq entries0509_eq test0508
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0508_eq
      entries0509_eq entries0510_eq test0509
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0509_eq
      entries0510_eq entries0511_eq test0510
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0510_eq
      entries0511_eq entries0512_eq test0511

end NavierStokes.Nonuniqueness.Exact.November.Strain
