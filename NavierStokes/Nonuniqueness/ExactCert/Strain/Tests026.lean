/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries025
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries026
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries027
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests018

/-!
# The rows 208 to 215 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `208` to `215` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0208` to `test0215` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests026_spec` (one example): `rowTest j` passes for the rows `208` to `215`.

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

/-- The test of the row `208` passes on the stored numbers of the rows `207`, `208`, `209`:
the guard and the second differences. -/
theorem test0208 : innerTest entries0207 entries0208 entries0209 = true := by
  cega

/-- The test of the row `209` passes on the stored numbers of the rows `208`, `209`, `210`:
the guard and the second differences. -/
theorem test0209 : innerTest entries0208 entries0209 entries0210 = true := by
  cega

/-- The test of the row `210` passes on the stored numbers of the rows `209`, `210`, `211`:
the guard and the second differences. -/
theorem test0210 : innerTest entries0209 entries0210 entries0211 = true := by
  cega

/-- The test of the row `211` passes on the stored numbers of the rows `210`, `211`, `212`:
the guard and the second differences. -/
theorem test0211 : innerTest entries0210 entries0211 entries0212 = true := by
  cega

/-- The test of the row `212` passes on the stored numbers of the rows `211`, `212`, `213`:
the guard and the second differences. -/
theorem test0212 : innerTest entries0211 entries0212 entries0213 = true := by
  cega

/-- The test of the row `213` passes on the stored numbers of the rows `212`, `213`, `214`:
the guard and the second differences. -/
theorem test0213 : innerTest entries0212 entries0213 entries0214 = true := by
  cega

/-- The test of the row `214` passes on the stored numbers of the rows `213`, `214`, `215`:
the guard and the second differences. -/
theorem test0214 : innerTest entries0213 entries0214 entries0215 = true := by
  cega

/-- The test of the row `215` passes on the stored numbers of the rows `214`, `215`, `216`:
the guard and the second differences. -/
theorem test0215 : innerTest entries0214 entries0215 entries0216 = true := by
  cega

/-- The test `rowTest j` passes for `208 ≤ j ≤ 215`. -/
theorem tests026_spec (j : ℕ) (ha : 208 ≤ j) (hb : j ≤ 215) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0207_eq
      entries0208_eq entries0209_eq test0208
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0208_eq
      entries0209_eq entries0210_eq test0209
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0209_eq
      entries0210_eq entries0211_eq test0210
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0210_eq
      entries0211_eq entries0212_eq test0211
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0211_eq
      entries0212_eq entries0213_eq test0212
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0212_eq
      entries0213_eq entries0214_eq test0213
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0213_eq
      entries0214_eq entries0215_eq test0214
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0214_eq
      entries0215_eq entries0216_eq test0215

end NavierStokes.Nonuniqueness.Exact.November.Strain
