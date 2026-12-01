/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries044
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries045
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries046
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests037

/-!
# The rows 360 to 367 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `360` to `367` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0360` to `test0367` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests045_spec` (one example): `rowTest j` passes for the rows `360` to `367`.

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

/-- The test of the row `360` passes on the stored numbers of the rows `359`, `360`, `361`:
the guard and the second differences. -/
theorem test0360 : innerTest entries0359 entries0360 entries0361 = true := by
  cega

/-- The test of the row `361` passes on the stored numbers of the rows `360`, `361`, `362`:
the guard and the second differences. -/
theorem test0361 : innerTest entries0360 entries0361 entries0362 = true := by
  cega

/-- The test of the row `362` passes on the stored numbers of the rows `361`, `362`, `363`:
the guard and the second differences. -/
theorem test0362 : innerTest entries0361 entries0362 entries0363 = true := by
  cega

/-- The test of the row `363` passes on the stored numbers of the rows `362`, `363`, `364`:
the guard and the second differences. -/
theorem test0363 : innerTest entries0362 entries0363 entries0364 = true := by
  cega

/-- The test of the row `364` passes on the stored numbers of the rows `363`, `364`, `365`:
the guard and the second differences. -/
theorem test0364 : innerTest entries0363 entries0364 entries0365 = true := by
  cega

/-- The test of the row `365` passes on the stored numbers of the rows `364`, `365`, `366`:
the guard and the second differences. -/
theorem test0365 : innerTest entries0364 entries0365 entries0366 = true := by
  cega

/-- The test of the row `366` passes on the stored numbers of the rows `365`, `366`, `367`:
the guard and the second differences. -/
theorem test0366 : innerTest entries0365 entries0366 entries0367 = true := by
  cega

/-- The test of the row `367` passes on the stored numbers of the rows `366`, `367`, `368`:
the guard and the second differences. -/
theorem test0367 : innerTest entries0366 entries0367 entries0368 = true := by
  cega

/-- The test `rowTest j` passes for `360 ≤ j ≤ 367`. -/
theorem tests045_spec (j : ℕ) (ha : 360 ≤ j) (hb : j ≤ 367) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0359_eq
      entries0360_eq entries0361_eq test0360
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0360_eq
      entries0361_eq entries0362_eq test0361
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0361_eq
      entries0362_eq entries0363_eq test0362
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0362_eq
      entries0363_eq entries0364_eq test0363
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0363_eq
      entries0364_eq entries0365_eq test0364
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0364_eq
      entries0365_eq entries0366_eq test0365
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0365_eq
      entries0366_eq entries0367_eq test0366
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0366_eq
      entries0367_eq entries0368_eq test0367

end NavierStokes.Nonuniqueness.Exact.November.Strain
