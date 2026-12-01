/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries032
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries033
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries034
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests025

/-!
# The rows 264 to 271 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `264` to `271` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0264` to `test0271` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests033_spec` (one example): `rowTest j` passes for the rows `264` to `271`.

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

/-- The test of the row `264` passes on the stored numbers of the rows `263`, `264`, `265`:
the guard and the second differences. -/
theorem test0264 : innerTest entries0263 entries0264 entries0265 = true := by
  cega

/-- The test of the row `265` passes on the stored numbers of the rows `264`, `265`, `266`:
the guard and the second differences. -/
theorem test0265 : innerTest entries0264 entries0265 entries0266 = true := by
  cega

/-- The test of the row `266` passes on the stored numbers of the rows `265`, `266`, `267`:
the guard and the second differences. -/
theorem test0266 : innerTest entries0265 entries0266 entries0267 = true := by
  cega

/-- The test of the row `267` passes on the stored numbers of the rows `266`, `267`, `268`:
the guard and the second differences. -/
theorem test0267 : innerTest entries0266 entries0267 entries0268 = true := by
  cega

/-- The test of the row `268` passes on the stored numbers of the rows `267`, `268`, `269`:
the guard and the second differences. -/
theorem test0268 : innerTest entries0267 entries0268 entries0269 = true := by
  cega

/-- The test of the row `269` passes on the stored numbers of the rows `268`, `269`, `270`:
the guard and the second differences. -/
theorem test0269 : innerTest entries0268 entries0269 entries0270 = true := by
  cega

/-- The test of the row `270` passes on the stored numbers of the rows `269`, `270`, `271`:
the guard and the second differences. -/
theorem test0270 : innerTest entries0269 entries0270 entries0271 = true := by
  cega

/-- The test of the row `271` passes on the stored numbers of the rows `270`, `271`, `272`:
the guard and the second differences. -/
theorem test0271 : innerTest entries0270 entries0271 entries0272 = true := by
  cega

/-- The test `rowTest j` passes for `264 ≤ j ≤ 271`. -/
theorem tests033_spec (j : ℕ) (ha : 264 ≤ j) (hb : j ≤ 271) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0263_eq
      entries0264_eq entries0265_eq test0264
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0264_eq
      entries0265_eq entries0266_eq test0265
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0265_eq
      entries0266_eq entries0267_eq test0266
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0266_eq
      entries0267_eq entries0268_eq test0267
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0267_eq
      entries0268_eq entries0269_eq test0268
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0268_eq
      entries0269_eq entries0270_eq test0269
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0269_eq
      entries0270_eq entries0271_eq test0270
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0270_eq
      entries0271_eq entries0272_eq test0271

end NavierStokes.Nonuniqueness.Exact.November.Strain
