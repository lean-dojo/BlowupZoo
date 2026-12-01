/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries041
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries042
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries043
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests034

/-!
# The rows 336 to 343 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `336` to `343` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0336` to `test0343` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests042_spec` (one example): `rowTest j` passes for the rows `336` to `343`.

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

/-- The test of the row `336` passes on the stored numbers of the rows `335`, `336`, `337`:
the guard and the second differences. -/
theorem test0336 : innerTest entries0335 entries0336 entries0337 = true := by
  cega

/-- The test of the row `337` passes on the stored numbers of the rows `336`, `337`, `338`:
the guard and the second differences. -/
theorem test0337 : innerTest entries0336 entries0337 entries0338 = true := by
  cega

/-- The test of the row `338` passes on the stored numbers of the rows `337`, `338`, `339`:
the guard and the second differences. -/
theorem test0338 : innerTest entries0337 entries0338 entries0339 = true := by
  cega

/-- The test of the row `339` passes on the stored numbers of the rows `338`, `339`, `340`:
the guard and the second differences. -/
theorem test0339 : innerTest entries0338 entries0339 entries0340 = true := by
  cega

/-- The test of the row `340` passes on the stored numbers of the rows `339`, `340`, `341`:
the guard and the second differences. -/
theorem test0340 : innerTest entries0339 entries0340 entries0341 = true := by
  cega

/-- The test of the row `341` passes on the stored numbers of the rows `340`, `341`, `342`:
the guard and the second differences. -/
theorem test0341 : innerTest entries0340 entries0341 entries0342 = true := by
  cega

/-- The test of the row `342` passes on the stored numbers of the rows `341`, `342`, `343`:
the guard and the second differences. -/
theorem test0342 : innerTest entries0341 entries0342 entries0343 = true := by
  cega

/-- The test of the row `343` passes on the stored numbers of the rows `342`, `343`, `344`:
the guard and the second differences. -/
theorem test0343 : innerTest entries0342 entries0343 entries0344 = true := by
  cega

/-- The test `rowTest j` passes for `336 ≤ j ≤ 343`. -/
theorem tests042_spec (j : ℕ) (ha : 336 ≤ j) (hb : j ≤ 343) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0335_eq
      entries0336_eq entries0337_eq test0336
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0336_eq
      entries0337_eq entries0338_eq test0337
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0337_eq
      entries0338_eq entries0339_eq test0338
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0338_eq
      entries0339_eq entries0340_eq test0339
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0339_eq
      entries0340_eq entries0341_eq test0340
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0340_eq
      entries0341_eq entries0342_eq test0341
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0341_eq
      entries0342_eq entries0343_eq test0342
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0342_eq
      entries0343_eq entries0344_eq test0343

end NavierStokes.Nonuniqueness.Exact.November.Strain
