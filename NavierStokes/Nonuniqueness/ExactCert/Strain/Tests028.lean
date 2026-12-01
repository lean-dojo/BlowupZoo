/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries027
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries028
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries029
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests020

/-!
# The rows 224 to 231 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `224` to `231` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0224` to `test0231` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests028_spec` (one example): `rowTest j` passes for the rows `224` to `231`.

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

/-- The test of the row `224` passes on the stored numbers of the rows `223`, `224`, `225`:
the guard and the second differences. -/
theorem test0224 : innerTest entries0223 entries0224 entries0225 = true := by
  cega

/-- The test of the row `225` passes on the stored numbers of the rows `224`, `225`, `226`:
the guard and the second differences. -/
theorem test0225 : innerTest entries0224 entries0225 entries0226 = true := by
  cega

/-- The test of the row `226` passes on the stored numbers of the rows `225`, `226`, `227`:
the guard and the second differences. -/
theorem test0226 : innerTest entries0225 entries0226 entries0227 = true := by
  cega

/-- The test of the row `227` passes on the stored numbers of the rows `226`, `227`, `228`:
the guard and the second differences. -/
theorem test0227 : innerTest entries0226 entries0227 entries0228 = true := by
  cega

/-- The test of the row `228` passes on the stored numbers of the rows `227`, `228`, `229`:
the guard and the second differences. -/
theorem test0228 : innerTest entries0227 entries0228 entries0229 = true := by
  cega

/-- The test of the row `229` passes on the stored numbers of the rows `228`, `229`, `230`:
the guard and the second differences. -/
theorem test0229 : innerTest entries0228 entries0229 entries0230 = true := by
  cega

/-- The test of the row `230` passes on the stored numbers of the rows `229`, `230`, `231`:
the guard and the second differences. -/
theorem test0230 : innerTest entries0229 entries0230 entries0231 = true := by
  cega

/-- The test of the row `231` passes on the stored numbers of the rows `230`, `231`, `232`:
the guard and the second differences. -/
theorem test0231 : innerTest entries0230 entries0231 entries0232 = true := by
  cega

/-- The test `rowTest j` passes for `224 ≤ j ≤ 231`. -/
theorem tests028_spec (j : ℕ) (ha : 224 ≤ j) (hb : j ≤ 231) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0223_eq
      entries0224_eq entries0225_eq test0224
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0224_eq
      entries0225_eq entries0226_eq test0225
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0225_eq
      entries0226_eq entries0227_eq test0226
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0226_eq
      entries0227_eq entries0228_eq test0227
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0227_eq
      entries0228_eq entries0229_eq test0228
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0228_eq
      entries0229_eq entries0230_eq test0229
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0229_eq
      entries0230_eq entries0231_eq test0230
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0230_eq
      entries0231_eq entries0232_eq test0231

end NavierStokes.Nonuniqueness.Exact.November.Strain
