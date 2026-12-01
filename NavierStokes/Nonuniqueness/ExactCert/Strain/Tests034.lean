/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries033
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries034
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries035
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests026

/-!
# The rows 272 to 279 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `272` to `279` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0272` to `test0279` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests034_spec` (one example): `rowTest j` passes for the rows `272` to `279`.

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

/-- The test of the row `272` passes on the stored numbers of the rows `271`, `272`, `273`:
the guard and the second differences. -/
theorem test0272 : innerTest entries0271 entries0272 entries0273 = true := by
  cega

/-- The test of the row `273` passes on the stored numbers of the rows `272`, `273`, `274`:
the guard and the second differences. -/
theorem test0273 : innerTest entries0272 entries0273 entries0274 = true := by
  cega

/-- The test of the row `274` passes on the stored numbers of the rows `273`, `274`, `275`:
the guard and the second differences. -/
theorem test0274 : innerTest entries0273 entries0274 entries0275 = true := by
  cega

/-- The test of the row `275` passes on the stored numbers of the rows `274`, `275`, `276`:
the guard and the second differences. -/
theorem test0275 : innerTest entries0274 entries0275 entries0276 = true := by
  cega

/-- The test of the row `276` passes on the stored numbers of the rows `275`, `276`, `277`:
the guard and the second differences. -/
theorem test0276 : innerTest entries0275 entries0276 entries0277 = true := by
  cega

/-- The test of the row `277` passes on the stored numbers of the rows `276`, `277`, `278`:
the guard and the second differences. -/
theorem test0277 : innerTest entries0276 entries0277 entries0278 = true := by
  cega

/-- The test of the row `278` passes on the stored numbers of the rows `277`, `278`, `279`:
the guard and the second differences. -/
theorem test0278 : innerTest entries0277 entries0278 entries0279 = true := by
  cega

/-- The test of the row `279` passes on the stored numbers of the rows `278`, `279`, `280`:
the guard and the second differences. -/
theorem test0279 : innerTest entries0278 entries0279 entries0280 = true := by
  cega

/-- The test `rowTest j` passes for `272 ≤ j ≤ 279`. -/
theorem tests034_spec (j : ℕ) (ha : 272 ≤ j) (hb : j ≤ 279) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0271_eq
      entries0272_eq entries0273_eq test0272
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0272_eq
      entries0273_eq entries0274_eq test0273
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0273_eq
      entries0274_eq entries0275_eq test0274
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0274_eq
      entries0275_eq entries0276_eq test0275
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0275_eq
      entries0276_eq entries0277_eq test0276
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0276_eq
      entries0277_eq entries0278_eq test0277
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0277_eq
      entries0278_eq entries0279_eq test0278
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0278_eq
      entries0279_eq entries0280_eq test0279

end NavierStokes.Nonuniqueness.Exact.November.Strain
