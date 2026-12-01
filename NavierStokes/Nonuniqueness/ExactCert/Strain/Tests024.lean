/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries023
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries024
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries025
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests016

/-!
# The rows 192 to 199 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `192` to `199` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0192` to `test0199` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests024_spec` (one example): `rowTest j` passes for the rows `192` to `199`.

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

/-- The test of the row `192` passes on the stored numbers of the rows `191`, `192`, `193`:
the guard and the second differences. -/
theorem test0192 : innerTest entries0191 entries0192 entries0193 = true := by
  cega

/-- The test of the row `193` passes on the stored numbers of the rows `192`, `193`, `194`:
the guard and the second differences. -/
theorem test0193 : innerTest entries0192 entries0193 entries0194 = true := by
  cega

/-- The test of the row `194` passes on the stored numbers of the rows `193`, `194`, `195`:
the guard and the second differences. -/
theorem test0194 : innerTest entries0193 entries0194 entries0195 = true := by
  cega

/-- The test of the row `195` passes on the stored numbers of the rows `194`, `195`, `196`:
the guard and the second differences. -/
theorem test0195 : innerTest entries0194 entries0195 entries0196 = true := by
  cega

/-- The test of the row `196` passes on the stored numbers of the rows `195`, `196`, `197`:
the guard and the second differences. -/
theorem test0196 : innerTest entries0195 entries0196 entries0197 = true := by
  cega

/-- The test of the row `197` passes on the stored numbers of the rows `196`, `197`, `198`:
the guard and the second differences. -/
theorem test0197 : innerTest entries0196 entries0197 entries0198 = true := by
  cega

/-- The test of the row `198` passes on the stored numbers of the rows `197`, `198`, `199`:
the guard and the second differences. -/
theorem test0198 : innerTest entries0197 entries0198 entries0199 = true := by
  cega

/-- The test of the row `199` passes on the stored numbers of the rows `198`, `199`, `200`:
the guard and the second differences. -/
theorem test0199 : innerTest entries0198 entries0199 entries0200 = true := by
  cega

/-- The test `rowTest j` passes for `192 ≤ j ≤ 199`. -/
theorem tests024_spec (j : ℕ) (ha : 192 ≤ j) (hb : j ≤ 199) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0191_eq
      entries0192_eq entries0193_eq test0192
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0192_eq
      entries0193_eq entries0194_eq test0193
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0193_eq
      entries0194_eq entries0195_eq test0194
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0194_eq
      entries0195_eq entries0196_eq test0195
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0195_eq
      entries0196_eq entries0197_eq test0196
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0196_eq
      entries0197_eq entries0198_eq test0197
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0197_eq
      entries0198_eq entries0199_eq test0198
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0198_eq
      entries0199_eq entries0200_eq test0199

end NavierStokes.Nonuniqueness.Exact.November.Strain
