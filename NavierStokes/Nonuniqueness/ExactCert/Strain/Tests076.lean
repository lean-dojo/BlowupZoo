/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries075
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries076
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries077
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests068

/-!
# The rows 608 to 615 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `608` to `615` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0608` to `test0615` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests076_spec` (one example): `rowTest j` passes for the rows `608` to `615`.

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

/-- The test of the row `608` passes on the stored numbers of the rows `607`, `608`, `609`:
the guard and the second differences. -/
theorem test0608 : innerTest entries0607 entries0608 entries0609 = true := by
  cega

/-- The test of the row `609` passes on the stored numbers of the rows `608`, `609`, `610`:
the guard and the second differences. -/
theorem test0609 : innerTest entries0608 entries0609 entries0610 = true := by
  cega

/-- The test of the row `610` passes on the stored numbers of the rows `609`, `610`, `611`:
the guard and the second differences. -/
theorem test0610 : innerTest entries0609 entries0610 entries0611 = true := by
  cega

/-- The test of the row `611` passes on the stored numbers of the rows `610`, `611`, `612`:
the guard and the second differences. -/
theorem test0611 : innerTest entries0610 entries0611 entries0612 = true := by
  cega

/-- The test of the row `612` passes on the stored numbers of the rows `611`, `612`, `613`:
the guard and the second differences. -/
theorem test0612 : innerTest entries0611 entries0612 entries0613 = true := by
  cega

/-- The test of the row `613` passes on the stored numbers of the rows `612`, `613`, `614`:
the guard and the second differences. -/
theorem test0613 : innerTest entries0612 entries0613 entries0614 = true := by
  cega

/-- The test of the row `614` passes on the stored numbers of the rows `613`, `614`, `615`:
the guard and the second differences. -/
theorem test0614 : innerTest entries0613 entries0614 entries0615 = true := by
  cega

/-- The test of the row `615` passes on the stored numbers of the rows `614`, `615`, `616`:
the guard and the second differences. -/
theorem test0615 : innerTest entries0614 entries0615 entries0616 = true := by
  cega

/-- The test `rowTest j` passes for `608 ≤ j ≤ 615`. -/
theorem tests076_spec (j : ℕ) (ha : 608 ≤ j) (hb : j ≤ 615) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0607_eq
      entries0608_eq entries0609_eq test0608
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0608_eq
      entries0609_eq entries0610_eq test0609
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0609_eq
      entries0610_eq entries0611_eq test0610
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0610_eq
      entries0611_eq entries0612_eq test0611
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0611_eq
      entries0612_eq entries0613_eq test0612
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0612_eq
      entries0613_eq entries0614_eq test0613
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0613_eq
      entries0614_eq entries0615_eq test0614
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0614_eq
      entries0615_eq entries0616_eq test0615

end NavierStokes.Nonuniqueness.Exact.November.Strain
