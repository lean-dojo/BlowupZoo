/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries055
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries056
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries057
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests048

/-!
# The rows 448 to 455 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `448` to `455` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0448` to `test0455` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests056_spec` (one example): `rowTest j` passes for the rows `448` to `455`.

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

/-- The test of the row `448` passes on the stored numbers of the rows `447`, `448`, `449`:
the guard and the second differences. -/
theorem test0448 : innerTest entries0447 entries0448 entries0449 = true := by
  cega

/-- The test of the row `449` passes on the stored numbers of the rows `448`, `449`, `450`:
the guard and the second differences. -/
theorem test0449 : innerTest entries0448 entries0449 entries0450 = true := by
  cega

/-- The test of the row `450` passes on the stored numbers of the rows `449`, `450`, `451`:
the guard and the second differences. -/
theorem test0450 : innerTest entries0449 entries0450 entries0451 = true := by
  cega

/-- The test of the row `451` passes on the stored numbers of the rows `450`, `451`, `452`:
the guard and the second differences. -/
theorem test0451 : innerTest entries0450 entries0451 entries0452 = true := by
  cega

/-- The test of the row `452` passes on the stored numbers of the rows `451`, `452`, `453`:
the guard and the second differences. -/
theorem test0452 : innerTest entries0451 entries0452 entries0453 = true := by
  cega

/-- The test of the row `453` passes on the stored numbers of the rows `452`, `453`, `454`:
the guard and the second differences. -/
theorem test0453 : innerTest entries0452 entries0453 entries0454 = true := by
  cega

/-- The test of the row `454` passes on the stored numbers of the rows `453`, `454`, `455`:
the guard and the second differences. -/
theorem test0454 : innerTest entries0453 entries0454 entries0455 = true := by
  cega

/-- The test of the row `455` passes on the stored numbers of the rows `454`, `455`, `456`:
the guard and the second differences. -/
theorem test0455 : innerTest entries0454 entries0455 entries0456 = true := by
  cega

/-- The test `rowTest j` passes for `448 ≤ j ≤ 455`. -/
theorem tests056_spec (j : ℕ) (ha : 448 ≤ j) (hb : j ≤ 455) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0447_eq
      entries0448_eq entries0449_eq test0448
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0448_eq
      entries0449_eq entries0450_eq test0449
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0449_eq
      entries0450_eq entries0451_eq test0450
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0450_eq
      entries0451_eq entries0452_eq test0451
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0451_eq
      entries0452_eq entries0453_eq test0452
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0452_eq
      entries0453_eq entries0454_eq test0453
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0453_eq
      entries0454_eq entries0455_eq test0454
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0454_eq
      entries0455_eq entries0456_eq test0455

end NavierStokes.Nonuniqueness.Exact.November.Strain
