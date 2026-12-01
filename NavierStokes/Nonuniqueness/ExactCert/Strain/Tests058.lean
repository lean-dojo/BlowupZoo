/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries057
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries058
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries059
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests050

/-!
# The rows 464 to 471 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `464` to `471` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0464` to `test0471` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests058_spec` (one example): `rowTest j` passes for the rows `464` to `471`.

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

/-- The test of the row `464` passes on the stored numbers of the rows `463`, `464`, `465`:
the guard and the second differences. -/
theorem test0464 : innerTest entries0463 entries0464 entries0465 = true := by
  cega

/-- The test of the row `465` passes on the stored numbers of the rows `464`, `465`, `466`:
the guard and the second differences. -/
theorem test0465 : innerTest entries0464 entries0465 entries0466 = true := by
  cega

/-- The test of the row `466` passes on the stored numbers of the rows `465`, `466`, `467`:
the guard and the second differences. -/
theorem test0466 : innerTest entries0465 entries0466 entries0467 = true := by
  cega

/-- The test of the row `467` passes on the stored numbers of the rows `466`, `467`, `468`:
the guard and the second differences. -/
theorem test0467 : innerTest entries0466 entries0467 entries0468 = true := by
  cega

/-- The test of the row `468` passes on the stored numbers of the rows `467`, `468`, `469`:
the guard and the second differences. -/
theorem test0468 : innerTest entries0467 entries0468 entries0469 = true := by
  cega

/-- The test of the row `469` passes on the stored numbers of the rows `468`, `469`, `470`:
the guard and the second differences. -/
theorem test0469 : innerTest entries0468 entries0469 entries0470 = true := by
  cega

/-- The test of the row `470` passes on the stored numbers of the rows `469`, `470`, `471`:
the guard and the second differences. -/
theorem test0470 : innerTest entries0469 entries0470 entries0471 = true := by
  cega

/-- The test of the row `471` passes on the stored numbers of the rows `470`, `471`, `472`:
the guard and the second differences. -/
theorem test0471 : innerTest entries0470 entries0471 entries0472 = true := by
  cega

/-- The test `rowTest j` passes for `464 ≤ j ≤ 471`. -/
theorem tests058_spec (j : ℕ) (ha : 464 ≤ j) (hb : j ≤ 471) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0463_eq
      entries0464_eq entries0465_eq test0464
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0464_eq
      entries0465_eq entries0466_eq test0465
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0465_eq
      entries0466_eq entries0467_eq test0466
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0466_eq
      entries0467_eq entries0468_eq test0467
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0467_eq
      entries0468_eq entries0469_eq test0468
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0468_eq
      entries0469_eq entries0470_eq test0469
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0469_eq
      entries0470_eq entries0471_eq test0470
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0470_eq
      entries0471_eq entries0472_eq test0471

end NavierStokes.Nonuniqueness.Exact.November.Strain
