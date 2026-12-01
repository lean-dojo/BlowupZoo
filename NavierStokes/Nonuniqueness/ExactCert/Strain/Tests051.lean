/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries050
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries051
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries052
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests043

/-!
# The rows 408 to 415 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `408` to `415` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0408` to `test0415` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests051_spec` (one example): `rowTest j` passes for the rows `408` to `415`.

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

/-- The test of the row `408` passes on the stored numbers of the rows `407`, `408`, `409`:
the guard and the second differences. -/
theorem test0408 : innerTest entries0407 entries0408 entries0409 = true := by
  cega

/-- The test of the row `409` passes on the stored numbers of the rows `408`, `409`, `410`:
the guard and the second differences. -/
theorem test0409 : innerTest entries0408 entries0409 entries0410 = true := by
  cega

/-- The test of the row `410` passes on the stored numbers of the rows `409`, `410`, `411`:
the guard and the second differences. -/
theorem test0410 : innerTest entries0409 entries0410 entries0411 = true := by
  cega

/-- The test of the row `411` passes on the stored numbers of the rows `410`, `411`, `412`:
the guard and the second differences. -/
theorem test0411 : innerTest entries0410 entries0411 entries0412 = true := by
  cega

/-- The test of the row `412` passes on the stored numbers of the rows `411`, `412`, `413`:
the guard and the second differences. -/
theorem test0412 : innerTest entries0411 entries0412 entries0413 = true := by
  cega

/-- The test of the row `413` passes on the stored numbers of the rows `412`, `413`, `414`:
the guard and the second differences. -/
theorem test0413 : innerTest entries0412 entries0413 entries0414 = true := by
  cega

/-- The test of the row `414` passes on the stored numbers of the rows `413`, `414`, `415`:
the guard and the second differences. -/
theorem test0414 : innerTest entries0413 entries0414 entries0415 = true := by
  cega

/-- The test of the row `415` passes on the stored numbers of the rows `414`, `415`, `416`:
the guard and the second differences. -/
theorem test0415 : innerTest entries0414 entries0415 entries0416 = true := by
  cega

/-- The test `rowTest j` passes for `408 ≤ j ≤ 415`. -/
theorem tests051_spec (j : ℕ) (ha : 408 ≤ j) (hb : j ≤ 415) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0407_eq
      entries0408_eq entries0409_eq test0408
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0408_eq
      entries0409_eq entries0410_eq test0409
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0409_eq
      entries0410_eq entries0411_eq test0410
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0410_eq
      entries0411_eq entries0412_eq test0411
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0411_eq
      entries0412_eq entries0413_eq test0412
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0412_eq
      entries0413_eq entries0414_eq test0413
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0413_eq
      entries0414_eq entries0415_eq test0414
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0414_eq
      entries0415_eq entries0416_eq test0415

end NavierStokes.Nonuniqueness.Exact.November.Strain
