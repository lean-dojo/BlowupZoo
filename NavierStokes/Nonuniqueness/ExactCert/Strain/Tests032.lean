/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries031
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries032
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries033
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests024

/-!
# The rows 256 to 263 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `256` to `263` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0256` to `test0263` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests032_spec` (one example): `rowTest j` passes for the rows `256` to `263`.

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

/-- The test of the row `256` passes on the stored numbers of the rows `255`, `256`, `257`:
the guard and the second differences. -/
theorem test0256 : innerTest entries0255 entries0256 entries0257 = true := by
  cega

/-- The test of the row `257` passes on the stored numbers of the rows `256`, `257`, `258`:
the guard and the second differences. -/
theorem test0257 : innerTest entries0256 entries0257 entries0258 = true := by
  cega

/-- The test of the row `258` passes on the stored numbers of the rows `257`, `258`, `259`:
the guard and the second differences. -/
theorem test0258 : innerTest entries0257 entries0258 entries0259 = true := by
  cega

/-- The test of the row `259` passes on the stored numbers of the rows `258`, `259`, `260`:
the guard and the second differences. -/
theorem test0259 : innerTest entries0258 entries0259 entries0260 = true := by
  cega

/-- The test of the row `260` passes on the stored numbers of the rows `259`, `260`, `261`:
the guard and the second differences. -/
theorem test0260 : innerTest entries0259 entries0260 entries0261 = true := by
  cega

/-- The test of the row `261` passes on the stored numbers of the rows `260`, `261`, `262`:
the guard and the second differences. -/
theorem test0261 : innerTest entries0260 entries0261 entries0262 = true := by
  cega

/-- The test of the row `262` passes on the stored numbers of the rows `261`, `262`, `263`:
the guard and the second differences. -/
theorem test0262 : innerTest entries0261 entries0262 entries0263 = true := by
  cega

/-- The test of the row `263` passes on the stored numbers of the rows `262`, `263`, `264`:
the guard and the second differences. -/
theorem test0263 : innerTest entries0262 entries0263 entries0264 = true := by
  cega

/-- The test `rowTest j` passes for `256 ≤ j ≤ 263`. -/
theorem tests032_spec (j : ℕ) (ha : 256 ≤ j) (hb : j ≤ 263) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0255_eq
      entries0256_eq entries0257_eq test0256
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0256_eq
      entries0257_eq entries0258_eq test0257
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0257_eq
      entries0258_eq entries0259_eq test0258
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0258_eq
      entries0259_eq entries0260_eq test0259
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0259_eq
      entries0260_eq entries0261_eq test0260
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0260_eq
      entries0261_eq entries0262_eq test0261
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0261_eq
      entries0262_eq entries0263_eq test0262
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0262_eq
      entries0263_eq entries0264_eq test0263

end NavierStokes.Nonuniqueness.Exact.November.Strain
