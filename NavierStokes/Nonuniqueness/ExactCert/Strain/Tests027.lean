/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries026
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries027
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries028
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests019

/-!
# The rows 216 to 223 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `216` to `223` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0216` to `test0223` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests027_spec` (one example): `rowTest j` passes for the rows `216` to `223`.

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

/-- The test of the row `216` passes on the stored numbers of the rows `215`, `216`, `217`:
the guard and the second differences. -/
theorem test0216 : innerTest entries0215 entries0216 entries0217 = true := by
  cega

/-- The test of the row `217` passes on the stored numbers of the rows `216`, `217`, `218`:
the guard and the second differences. -/
theorem test0217 : innerTest entries0216 entries0217 entries0218 = true := by
  cega

/-- The test of the row `218` passes on the stored numbers of the rows `217`, `218`, `219`:
the guard and the second differences. -/
theorem test0218 : innerTest entries0217 entries0218 entries0219 = true := by
  cega

/-- The test of the row `219` passes on the stored numbers of the rows `218`, `219`, `220`:
the guard and the second differences. -/
theorem test0219 : innerTest entries0218 entries0219 entries0220 = true := by
  cega

/-- The test of the row `220` passes on the stored numbers of the rows `219`, `220`, `221`:
the guard and the second differences. -/
theorem test0220 : innerTest entries0219 entries0220 entries0221 = true := by
  cega

/-- The test of the row `221` passes on the stored numbers of the rows `220`, `221`, `222`:
the guard and the second differences. -/
theorem test0221 : innerTest entries0220 entries0221 entries0222 = true := by
  cega

/-- The test of the row `222` passes on the stored numbers of the rows `221`, `222`, `223`:
the guard and the second differences. -/
theorem test0222 : innerTest entries0221 entries0222 entries0223 = true := by
  cega

/-- The test of the row `223` passes on the stored numbers of the rows `222`, `223`, `224`:
the guard and the second differences. -/
theorem test0223 : innerTest entries0222 entries0223 entries0224 = true := by
  cega

/-- The test `rowTest j` passes for `216 ≤ j ≤ 223`. -/
theorem tests027_spec (j : ℕ) (ha : 216 ≤ j) (hb : j ≤ 223) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0215_eq
      entries0216_eq entries0217_eq test0216
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0216_eq
      entries0217_eq entries0218_eq test0217
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0217_eq
      entries0218_eq entries0219_eq test0218
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0218_eq
      entries0219_eq entries0220_eq test0219
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0219_eq
      entries0220_eq entries0221_eq test0220
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0220_eq
      entries0221_eq entries0222_eq test0221
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0221_eq
      entries0222_eq entries0223_eq test0222
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0222_eq
      entries0223_eq entries0224_eq test0223

end NavierStokes.Nonuniqueness.Exact.November.Strain
