/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries036
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries037
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries038
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests029

/-!
# The rows 296 to 303 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `296` to `303` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0296` to `test0303` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests037_spec` (one example): `rowTest j` passes for the rows `296` to `303`.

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

/-- The test of the row `296` passes on the stored numbers of the rows `295`, `296`, `297`:
the guard and the second differences. -/
theorem test0296 : innerTest entries0295 entries0296 entries0297 = true := by
  cega

/-- The test of the row `297` passes on the stored numbers of the rows `296`, `297`, `298`:
the guard and the second differences. -/
theorem test0297 : innerTest entries0296 entries0297 entries0298 = true := by
  cega

/-- The test of the row `298` passes on the stored numbers of the rows `297`, `298`, `299`:
the guard and the second differences. -/
theorem test0298 : innerTest entries0297 entries0298 entries0299 = true := by
  cega

/-- The test of the row `299` passes on the stored numbers of the rows `298`, `299`, `300`:
the guard and the second differences. -/
theorem test0299 : innerTest entries0298 entries0299 entries0300 = true := by
  cega

/-- The test of the row `300` passes on the stored numbers of the rows `299`, `300`, `301`:
the guard and the second differences. -/
theorem test0300 : innerTest entries0299 entries0300 entries0301 = true := by
  cega

/-- The test of the row `301` passes on the stored numbers of the rows `300`, `301`, `302`:
the guard and the second differences. -/
theorem test0301 : innerTest entries0300 entries0301 entries0302 = true := by
  cega

/-- The test of the row `302` passes on the stored numbers of the rows `301`, `302`, `303`:
the guard and the second differences. -/
theorem test0302 : innerTest entries0301 entries0302 entries0303 = true := by
  cega

/-- The test of the row `303` passes on the stored numbers of the rows `302`, `303`, `304`:
the guard and the second differences. -/
theorem test0303 : innerTest entries0302 entries0303 entries0304 = true := by
  cega

/-- The test `rowTest j` passes for `296 ≤ j ≤ 303`. -/
theorem tests037_spec (j : ℕ) (ha : 296 ≤ j) (hb : j ≤ 303) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0295_eq
      entries0296_eq entries0297_eq test0296
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0296_eq
      entries0297_eq entries0298_eq test0297
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0297_eq
      entries0298_eq entries0299_eq test0298
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0298_eq
      entries0299_eq entries0300_eq test0299
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0299_eq
      entries0300_eq entries0301_eq test0300
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0300_eq
      entries0301_eq entries0302_eq test0301
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0301_eq
      entries0302_eq entries0303_eq test0302
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0302_eq
      entries0303_eq entries0304_eq test0303

end NavierStokes.Nonuniqueness.Exact.November.Strain
