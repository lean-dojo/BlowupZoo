/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries030
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries031
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries032
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests023

/-!
# The rows 248 to 255 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `248` to `255` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0248` to `test0255` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests031_spec` (one example): `rowTest j` passes for the rows `248` to `255`.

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

/-- The test of the row `248` passes on the stored numbers of the rows `247`, `248`, `249`:
the guard and the second differences. -/
theorem test0248 : innerTest entries0247 entries0248 entries0249 = true := by
  cega

/-- The test of the row `249` passes on the stored numbers of the rows `248`, `249`, `250`:
the guard and the second differences. -/
theorem test0249 : innerTest entries0248 entries0249 entries0250 = true := by
  cega

/-- The test of the row `250` passes on the stored numbers of the rows `249`, `250`, `251`:
the guard and the second differences. -/
theorem test0250 : innerTest entries0249 entries0250 entries0251 = true := by
  cega

/-- The test of the row `251` passes on the stored numbers of the rows `250`, `251`, `252`:
the guard and the second differences. -/
theorem test0251 : innerTest entries0250 entries0251 entries0252 = true := by
  cega

/-- The test of the row `252` passes on the stored numbers of the rows `251`, `252`, `253`:
the guard and the second differences. -/
theorem test0252 : innerTest entries0251 entries0252 entries0253 = true := by
  cega

/-- The test of the row `253` passes on the stored numbers of the rows `252`, `253`, `254`:
the guard and the second differences. -/
theorem test0253 : innerTest entries0252 entries0253 entries0254 = true := by
  cega

/-- The test of the row `254` passes on the stored numbers of the rows `253`, `254`, `255`:
the guard and the second differences. -/
theorem test0254 : innerTest entries0253 entries0254 entries0255 = true := by
  cega

/-- The test of the row `255` passes on the stored numbers of the rows `254`, `255`, `256`:
the guard and the second differences. -/
theorem test0255 : innerTest entries0254 entries0255 entries0256 = true := by
  cega

/-- The test `rowTest j` passes for `248 ≤ j ≤ 255`. -/
theorem tests031_spec (j : ℕ) (ha : 248 ≤ j) (hb : j ≤ 255) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0247_eq
      entries0248_eq entries0249_eq test0248
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0248_eq
      entries0249_eq entries0250_eq test0249
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0249_eq
      entries0250_eq entries0251_eq test0250
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0250_eq
      entries0251_eq entries0252_eq test0251
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0251_eq
      entries0252_eq entries0253_eq test0252
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0252_eq
      entries0253_eq entries0254_eq test0253
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0253_eq
      entries0254_eq entries0255_eq test0254
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0254_eq
      entries0255_eq entries0256_eq test0255

end NavierStokes.Nonuniqueness.Exact.November.Strain
