/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries029
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries030
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries031
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests022

/-!
# The rows 240 to 247 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `240` to `247` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0240` to `test0247` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests030_spec` (one example): `rowTest j` passes for the rows `240` to `247`.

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

/-- The test of the row `240` passes on the stored numbers of the rows `239`, `240`, `241`:
the guard and the second differences. -/
theorem test0240 : innerTest entries0239 entries0240 entries0241 = true := by
  cega

/-- The test of the row `241` passes on the stored numbers of the rows `240`, `241`, `242`:
the guard and the second differences. -/
theorem test0241 : innerTest entries0240 entries0241 entries0242 = true := by
  cega

/-- The test of the row `242` passes on the stored numbers of the rows `241`, `242`, `243`:
the guard and the second differences. -/
theorem test0242 : innerTest entries0241 entries0242 entries0243 = true := by
  cega

/-- The test of the row `243` passes on the stored numbers of the rows `242`, `243`, `244`:
the guard and the second differences. -/
theorem test0243 : innerTest entries0242 entries0243 entries0244 = true := by
  cega

/-- The test of the row `244` passes on the stored numbers of the rows `243`, `244`, `245`:
the guard and the second differences. -/
theorem test0244 : innerTest entries0243 entries0244 entries0245 = true := by
  cega

/-- The test of the row `245` passes on the stored numbers of the rows `244`, `245`, `246`:
the guard and the second differences. -/
theorem test0245 : innerTest entries0244 entries0245 entries0246 = true := by
  cega

/-- The test of the row `246` passes on the stored numbers of the rows `245`, `246`, `247`:
the guard and the second differences. -/
theorem test0246 : innerTest entries0245 entries0246 entries0247 = true := by
  cega

/-- The test of the row `247` passes on the stored numbers of the rows `246`, `247`, `248`:
the guard and the second differences. -/
theorem test0247 : innerTest entries0246 entries0247 entries0248 = true := by
  cega

/-- The test `rowTest j` passes for `240 ≤ j ≤ 247`. -/
theorem tests030_spec (j : ℕ) (ha : 240 ≤ j) (hb : j ≤ 247) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0239_eq
      entries0240_eq entries0241_eq test0240
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0240_eq
      entries0241_eq entries0242_eq test0241
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0241_eq
      entries0242_eq entries0243_eq test0242
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0242_eq
      entries0243_eq entries0244_eq test0243
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0243_eq
      entries0244_eq entries0245_eq test0244
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0244_eq
      entries0245_eq entries0246_eq test0245
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0245_eq
      entries0246_eq entries0247_eq test0246
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0246_eq
      entries0247_eq entries0248_eq test0247

end NavierStokes.Nonuniqueness.Exact.November.Strain
