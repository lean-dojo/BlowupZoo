/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries010
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries011
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries012
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests003

/-!
# The rows 88 to 95 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `88` to `95` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0088` to `test0095` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests011_spec` (one example): `rowTest j` passes for the rows `88` to `95`.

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

/-- The test of the row `88` passes on the stored numbers of the rows `87`, `88`, `89`:
the guard and the second differences. -/
theorem test0088 : innerTest entries0087 entries0088 entries0089 = true := by
  cega

/-- The test of the row `89` passes on the stored numbers of the rows `88`, `89`, `90`:
the guard and the second differences. -/
theorem test0089 : innerTest entries0088 entries0089 entries0090 = true := by
  cega

/-- The test of the row `90` passes on the stored numbers of the rows `89`, `90`, `91`:
the guard and the second differences. -/
theorem test0090 : innerTest entries0089 entries0090 entries0091 = true := by
  cega

/-- The test of the row `91` passes on the stored numbers of the rows `90`, `91`, `92`:
the guard and the second differences. -/
theorem test0091 : innerTest entries0090 entries0091 entries0092 = true := by
  cega

/-- The test of the row `92` passes on the stored numbers of the rows `91`, `92`, `93`:
the guard and the second differences. -/
theorem test0092 : innerTest entries0091 entries0092 entries0093 = true := by
  cega

/-- The test of the row `93` passes on the stored numbers of the rows `92`, `93`, `94`:
the guard and the second differences. -/
theorem test0093 : innerTest entries0092 entries0093 entries0094 = true := by
  cega

/-- The test of the row `94` passes on the stored numbers of the rows `93`, `94`, `95`:
the guard and the second differences. -/
theorem test0094 : innerTest entries0093 entries0094 entries0095 = true := by
  cega

/-- The test of the row `95` passes on the stored numbers of the rows `94`, `95`, `96`:
the guard and the second differences. -/
theorem test0095 : innerTest entries0094 entries0095 entries0096 = true := by
  cega

/-- The test `rowTest j` passes for `88 ≤ j ≤ 95`. -/
theorem tests011_spec (j : ℕ) (ha : 88 ≤ j) (hb : j ≤ 95) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0087_eq
      entries0088_eq entries0089_eq test0088
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0088_eq
      entries0089_eq entries0090_eq test0089
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0089_eq
      entries0090_eq entries0091_eq test0090
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0090_eq
      entries0091_eq entries0092_eq test0091
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0091_eq
      entries0092_eq entries0093_eq test0092
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0092_eq
      entries0093_eq entries0094_eq test0093
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0093_eq
      entries0094_eq entries0095_eq test0094
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0094_eq
      entries0095_eq entries0096_eq test0095

end NavierStokes.Nonuniqueness.Exact.November.Strain
