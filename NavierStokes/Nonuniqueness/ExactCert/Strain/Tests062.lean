/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries061
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries062
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries063
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests054

/-!
# The rows 496 to 503 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `496` to `503` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0496` to `test0503` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests062_spec` (one example): `rowTest j` passes for the rows `496` to `503`.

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

/-- The test of the row `496` passes on the stored numbers of the rows `495`, `496`, `497`:
the guard and the second differences. -/
theorem test0496 : innerTest entries0495 entries0496 entries0497 = true := by
  cega

/-- The test of the row `497` passes on the stored numbers of the rows `496`, `497`, `498`:
the guard and the second differences. -/
theorem test0497 : innerTest entries0496 entries0497 entries0498 = true := by
  cega

/-- The test of the row `498` passes on the stored numbers of the rows `497`, `498`, `499`:
the guard and the second differences. -/
theorem test0498 : innerTest entries0497 entries0498 entries0499 = true := by
  cega

/-- The test of the row `499` passes on the stored numbers of the rows `498`, `499`, `500`:
the guard and the second differences. -/
theorem test0499 : innerTest entries0498 entries0499 entries0500 = true := by
  cega

/-- The test of the row `500` passes on the stored numbers of the rows `499`, `500`, `501`:
the guard and the second differences. -/
theorem test0500 : innerTest entries0499 entries0500 entries0501 = true := by
  cega

/-- The test of the row `501` passes on the stored numbers of the rows `500`, `501`, `502`:
the guard and the second differences. -/
theorem test0501 : innerTest entries0500 entries0501 entries0502 = true := by
  cega

/-- The test of the row `502` passes on the stored numbers of the rows `501`, `502`, `503`:
the guard and the second differences. -/
theorem test0502 : innerTest entries0501 entries0502 entries0503 = true := by
  cega

/-- The test of the row `503` passes on the stored numbers of the rows `502`, `503`, `504`:
the guard and the second differences. -/
theorem test0503 : innerTest entries0502 entries0503 entries0504 = true := by
  cega

/-- The test `rowTest j` passes for `496 ≤ j ≤ 503`. -/
theorem tests062_spec (j : ℕ) (ha : 496 ≤ j) (hb : j ≤ 503) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0495_eq
      entries0496_eq entries0497_eq test0496
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0496_eq
      entries0497_eq entries0498_eq test0497
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0497_eq
      entries0498_eq entries0499_eq test0498
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0498_eq
      entries0499_eq entries0500_eq test0499
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0499_eq
      entries0500_eq entries0501_eq test0500
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0500_eq
      entries0501_eq entries0502_eq test0501
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0501_eq
      entries0502_eq entries0503_eq test0502
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0502_eq
      entries0503_eq entries0504_eq test0503

end NavierStokes.Nonuniqueness.Exact.November.Strain
