/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries024
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries025
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries026
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests017

/-!
# The rows 200 to 207 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `200` to `207` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0200` to `test0207` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests025_spec` (one example): `rowTest j` passes for the rows `200` to `207`.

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

/-- The test of the row `200` passes on the stored numbers of the rows `199`, `200`, `201`:
the guard and the second differences. -/
theorem test0200 : innerTest entries0199 entries0200 entries0201 = true := by
  cega

/-- The test of the row `201` passes on the stored numbers of the rows `200`, `201`, `202`:
the guard and the second differences. -/
theorem test0201 : innerTest entries0200 entries0201 entries0202 = true := by
  cega

/-- The test of the row `202` passes on the stored numbers of the rows `201`, `202`, `203`:
the guard and the second differences. -/
theorem test0202 : innerTest entries0201 entries0202 entries0203 = true := by
  cega

/-- The test of the row `203` passes on the stored numbers of the rows `202`, `203`, `204`:
the guard and the second differences. -/
theorem test0203 : innerTest entries0202 entries0203 entries0204 = true := by
  cega

/-- The test of the row `204` passes on the stored numbers of the rows `203`, `204`, `205`:
the guard and the second differences. -/
theorem test0204 : innerTest entries0203 entries0204 entries0205 = true := by
  cega

/-- The test of the row `205` passes on the stored numbers of the rows `204`, `205`, `206`:
the guard and the second differences. -/
theorem test0205 : innerTest entries0204 entries0205 entries0206 = true := by
  cega

/-- The test of the row `206` passes on the stored numbers of the rows `205`, `206`, `207`:
the guard and the second differences. -/
theorem test0206 : innerTest entries0205 entries0206 entries0207 = true := by
  cega

/-- The test of the row `207` passes on the stored numbers of the rows `206`, `207`, `208`:
the guard and the second differences. -/
theorem test0207 : innerTest entries0206 entries0207 entries0208 = true := by
  cega

/-- The test `rowTest j` passes for `200 ≤ j ≤ 207`. -/
theorem tests025_spec (j : ℕ) (ha : 200 ≤ j) (hb : j ≤ 207) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0199_eq
      entries0200_eq entries0201_eq test0200
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0200_eq
      entries0201_eq entries0202_eq test0201
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0201_eq
      entries0202_eq entries0203_eq test0202
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0202_eq
      entries0203_eq entries0204_eq test0203
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0203_eq
      entries0204_eq entries0205_eq test0204
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0204_eq
      entries0205_eq entries0206_eq test0205
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0205_eq
      entries0206_eq entries0207_eq test0206
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0206_eq
      entries0207_eq entries0208_eq test0207

end NavierStokes.Nonuniqueness.Exact.November.Strain
