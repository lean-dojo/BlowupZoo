/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries011
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries012
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries013
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests004

/-!
# The rows 96 to 103 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `96` to `103` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0096` to `test0103` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests012_spec` (one example): `rowTest j` passes for the rows `96` to `103`.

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

/-- The test of the row `96` passes on the stored numbers of the rows `95`, `96`, `97`:
the guard and the second differences. -/
theorem test0096 : innerTest entries0095 entries0096 entries0097 = true := by
  cega

/-- The test of the row `97` passes on the stored numbers of the rows `96`, `97`, `98`:
the guard and the second differences. -/
theorem test0097 : innerTest entries0096 entries0097 entries0098 = true := by
  cega

/-- The test of the row `98` passes on the stored numbers of the rows `97`, `98`, `99`:
the guard and the second differences. -/
theorem test0098 : innerTest entries0097 entries0098 entries0099 = true := by
  cega

/-- The test of the row `99` passes on the stored numbers of the rows `98`, `99`, `100`:
the guard and the second differences. -/
theorem test0099 : innerTest entries0098 entries0099 entries0100 = true := by
  cega

/-- The test of the row `100` passes on the stored numbers of the rows `99`, `100`, `101`:
the guard and the second differences. -/
theorem test0100 : innerTest entries0099 entries0100 entries0101 = true := by
  cega

/-- The test of the row `101` passes on the stored numbers of the rows `100`, `101`, `102`:
the guard and the second differences. -/
theorem test0101 : innerTest entries0100 entries0101 entries0102 = true := by
  cega

/-- The test of the row `102` passes on the stored numbers of the rows `101`, `102`, `103`:
the guard and the second differences. -/
theorem test0102 : innerTest entries0101 entries0102 entries0103 = true := by
  cega

/-- The test of the row `103` passes on the stored numbers of the rows `102`, `103`, `104`:
the guard and the second differences. -/
theorem test0103 : innerTest entries0102 entries0103 entries0104 = true := by
  cega

/-- The test `rowTest j` passes for `96 ≤ j ≤ 103`. -/
theorem tests012_spec (j : ℕ) (ha : 96 ≤ j) (hb : j ≤ 103) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0095_eq
      entries0096_eq entries0097_eq test0096
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0096_eq
      entries0097_eq entries0098_eq test0097
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0097_eq
      entries0098_eq entries0099_eq test0098
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0098_eq
      entries0099_eq entries0100_eq test0099
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0099_eq
      entries0100_eq entries0101_eq test0100
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0100_eq
      entries0101_eq entries0102_eq test0101
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0101_eq
      entries0102_eq entries0103_eq test0102
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0102_eq
      entries0103_eq entries0104_eq test0103

end NavierStokes.Nonuniqueness.Exact.November.Strain
