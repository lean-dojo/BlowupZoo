/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries051
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries052
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries053
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests044

/-!
# The rows 416 to 423 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `416` to `423` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0416` to `test0423` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests052_spec` (one example): `rowTest j` passes for the rows `416` to `423`.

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

/-- The test of the row `416` passes on the stored numbers of the rows `415`, `416`, `417`:
the guard and the second differences. -/
theorem test0416 : innerTest entries0415 entries0416 entries0417 = true := by
  cega

/-- The test of the row `417` passes on the stored numbers of the rows `416`, `417`, `418`:
the guard and the second differences. -/
theorem test0417 : innerTest entries0416 entries0417 entries0418 = true := by
  cega

/-- The test of the row `418` passes on the stored numbers of the rows `417`, `418`, `419`:
the guard and the second differences. -/
theorem test0418 : innerTest entries0417 entries0418 entries0419 = true := by
  cega

/-- The test of the row `419` passes on the stored numbers of the rows `418`, `419`, `420`:
the guard and the second differences. -/
theorem test0419 : innerTest entries0418 entries0419 entries0420 = true := by
  cega

/-- The test of the row `420` passes on the stored numbers of the rows `419`, `420`, `421`:
the guard and the second differences. -/
theorem test0420 : innerTest entries0419 entries0420 entries0421 = true := by
  cega

/-- The test of the row `421` passes on the stored numbers of the rows `420`, `421`, `422`:
the guard and the second differences. -/
theorem test0421 : innerTest entries0420 entries0421 entries0422 = true := by
  cega

/-- The test of the row `422` passes on the stored numbers of the rows `421`, `422`, `423`:
the guard and the second differences. -/
theorem test0422 : innerTest entries0421 entries0422 entries0423 = true := by
  cega

/-- The test of the row `423` passes on the stored numbers of the rows `422`, `423`, `424`:
the guard and the second differences. -/
theorem test0423 : innerTest entries0422 entries0423 entries0424 = true := by
  cega

/-- The test `rowTest j` passes for `416 ≤ j ≤ 423`. -/
theorem tests052_spec (j : ℕ) (ha : 416 ≤ j) (hb : j ≤ 423) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0415_eq
      entries0416_eq entries0417_eq test0416
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0416_eq
      entries0417_eq entries0418_eq test0417
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0417_eq
      entries0418_eq entries0419_eq test0418
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0418_eq
      entries0419_eq entries0420_eq test0419
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0419_eq
      entries0420_eq entries0421_eq test0420
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0420_eq
      entries0421_eq entries0422_eq test0421
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0421_eq
      entries0422_eq entries0423_eq test0422
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0422_eq
      entries0423_eq entries0424_eq test0423

end NavierStokes.Nonuniqueness.Exact.November.Strain
