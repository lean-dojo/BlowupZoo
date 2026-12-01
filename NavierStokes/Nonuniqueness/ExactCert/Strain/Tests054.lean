/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries053
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries054
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries055
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests046

/-!
# The rows 432 to 439 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `432` to `439` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0432` to `test0439` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests054_spec` (one example): `rowTest j` passes for the rows `432` to `439`.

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

/-- The test of the row `432` passes on the stored numbers of the rows `431`, `432`, `433`:
the guard and the second differences. -/
theorem test0432 : innerTest entries0431 entries0432 entries0433 = true := by
  cega

/-- The test of the row `433` passes on the stored numbers of the rows `432`, `433`, `434`:
the guard and the second differences. -/
theorem test0433 : innerTest entries0432 entries0433 entries0434 = true := by
  cega

/-- The test of the row `434` passes on the stored numbers of the rows `433`, `434`, `435`:
the guard and the second differences. -/
theorem test0434 : innerTest entries0433 entries0434 entries0435 = true := by
  cega

/-- The test of the row `435` passes on the stored numbers of the rows `434`, `435`, `436`:
the guard and the second differences. -/
theorem test0435 : innerTest entries0434 entries0435 entries0436 = true := by
  cega

/-- The test of the row `436` passes on the stored numbers of the rows `435`, `436`, `437`:
the guard and the second differences. -/
theorem test0436 : innerTest entries0435 entries0436 entries0437 = true := by
  cega

/-- The test of the row `437` passes on the stored numbers of the rows `436`, `437`, `438`:
the guard and the second differences. -/
theorem test0437 : innerTest entries0436 entries0437 entries0438 = true := by
  cega

/-- The test of the row `438` passes on the stored numbers of the rows `437`, `438`, `439`:
the guard and the second differences. -/
theorem test0438 : innerTest entries0437 entries0438 entries0439 = true := by
  cega

/-- The test of the row `439` passes on the stored numbers of the rows `438`, `439`, `440`:
the guard and the second differences. -/
theorem test0439 : innerTest entries0438 entries0439 entries0440 = true := by
  cega

/-- The test `rowTest j` passes for `432 ≤ j ≤ 439`. -/
theorem tests054_spec (j : ℕ) (ha : 432 ≤ j) (hb : j ≤ 439) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0431_eq
      entries0432_eq entries0433_eq test0432
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0432_eq
      entries0433_eq entries0434_eq test0433
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0433_eq
      entries0434_eq entries0435_eq test0434
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0434_eq
      entries0435_eq entries0436_eq test0435
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0435_eq
      entries0436_eq entries0437_eq test0436
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0436_eq
      entries0437_eq entries0438_eq test0437
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0437_eq
      entries0438_eq entries0439_eq test0438
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0438_eq
      entries0439_eq entries0440_eq test0439

end NavierStokes.Nonuniqueness.Exact.November.Strain
