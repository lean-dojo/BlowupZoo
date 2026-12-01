/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries042
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries043
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries044
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests035

/-!
# The rows 344 to 351 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `344` to `351` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0344` to `test0351` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests043_spec` (one example): `rowTest j` passes for the rows `344` to `351`.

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

/-- The test of the row `344` passes on the stored numbers of the rows `343`, `344`, `345`:
the guard and the second differences. -/
theorem test0344 : innerTest entries0343 entries0344 entries0345 = true := by
  cega

/-- The test of the row `345` passes on the stored numbers of the rows `344`, `345`, `346`:
the guard and the second differences. -/
theorem test0345 : innerTest entries0344 entries0345 entries0346 = true := by
  cega

/-- The test of the row `346` passes on the stored numbers of the rows `345`, `346`, `347`:
the guard and the second differences. -/
theorem test0346 : innerTest entries0345 entries0346 entries0347 = true := by
  cega

/-- The test of the row `347` passes on the stored numbers of the rows `346`, `347`, `348`:
the guard and the second differences. -/
theorem test0347 : innerTest entries0346 entries0347 entries0348 = true := by
  cega

/-- The test of the row `348` passes on the stored numbers of the rows `347`, `348`, `349`:
the guard and the second differences. -/
theorem test0348 : innerTest entries0347 entries0348 entries0349 = true := by
  cega

/-- The test of the row `349` passes on the stored numbers of the rows `348`, `349`, `350`:
the guard and the second differences. -/
theorem test0349 : innerTest entries0348 entries0349 entries0350 = true := by
  cega

/-- The test of the row `350` passes on the stored numbers of the rows `349`, `350`, `351`:
the guard and the second differences. -/
theorem test0350 : innerTest entries0349 entries0350 entries0351 = true := by
  cega

/-- The test of the row `351` passes on the stored numbers of the rows `350`, `351`, `352`:
the guard and the second differences. -/
theorem test0351 : innerTest entries0350 entries0351 entries0352 = true := by
  cega

/-- The test `rowTest j` passes for `344 ≤ j ≤ 351`. -/
theorem tests043_spec (j : ℕ) (ha : 344 ≤ j) (hb : j ≤ 351) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0343_eq
      entries0344_eq entries0345_eq test0344
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0344_eq
      entries0345_eq entries0346_eq test0345
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0345_eq
      entries0346_eq entries0347_eq test0346
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0346_eq
      entries0347_eq entries0348_eq test0347
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0347_eq
      entries0348_eq entries0349_eq test0348
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0348_eq
      entries0349_eq entries0350_eq test0349
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0349_eq
      entries0350_eq entries0351_eq test0350
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0350_eq
      entries0351_eq entries0352_eq test0351

end NavierStokes.Nonuniqueness.Exact.November.Strain
