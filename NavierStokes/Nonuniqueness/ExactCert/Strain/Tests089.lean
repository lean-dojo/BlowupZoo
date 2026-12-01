/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries088
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries089
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries090
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests081

/-!
# The rows 712 to 719 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `712` to `719` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0712` to `test0719` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests089_spec` (one example): `rowTest j` passes for the rows `712` to `719`.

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

/-- The test of the row `712` passes on the stored numbers of the rows `711`, `712`, `713`:
the guard and the second differences. -/
theorem test0712 : innerTest entries0711 entries0712 entries0713 = true := by
  cega

/-- The test of the row `713` passes on the stored numbers of the rows `712`, `713`, `714`:
the guard and the second differences. -/
theorem test0713 : innerTest entries0712 entries0713 entries0714 = true := by
  cega

/-- The test of the row `714` passes on the stored numbers of the rows `713`, `714`, `715`:
the guard and the second differences. -/
theorem test0714 : innerTest entries0713 entries0714 entries0715 = true := by
  cega

/-- The test of the row `715` passes on the stored numbers of the rows `714`, `715`, `716`:
the guard and the second differences. -/
theorem test0715 : innerTest entries0714 entries0715 entries0716 = true := by
  cega

/-- The test of the row `716` passes on the stored numbers of the rows `715`, `716`, `717`:
the guard and the second differences. -/
theorem test0716 : innerTest entries0715 entries0716 entries0717 = true := by
  cega

/-- The test of the row `717` passes on the stored numbers of the rows `716`, `717`, `718`:
the guard and the second differences. -/
theorem test0717 : innerTest entries0716 entries0717 entries0718 = true := by
  cega

/-- The test of the row `718` passes on the stored numbers of the rows `717`, `718`, `719`:
the guard and the second differences. -/
theorem test0718 : innerTest entries0717 entries0718 entries0719 = true := by
  cega

/-- The test of the row `719` passes on the stored numbers of the rows `718`, `719`, `720`:
the guard and the second differences. -/
theorem test0719 : innerTest entries0718 entries0719 entries0720 = true := by
  cega

/-- The test `rowTest j` passes for `712 ≤ j ≤ 719`. -/
theorem tests089_spec (j : ℕ) (ha : 712 ≤ j) (hb : j ≤ 719) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0711_eq
      entries0712_eq entries0713_eq test0712
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0712_eq
      entries0713_eq entries0714_eq test0713
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0713_eq
      entries0714_eq entries0715_eq test0714
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0714_eq
      entries0715_eq entries0716_eq test0715
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0715_eq
      entries0716_eq entries0717_eq test0716
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0716_eq
      entries0717_eq entries0718_eq test0717
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0717_eq
      entries0718_eq entries0719_eq test0718
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0718_eq
      entries0719_eq entries0720_eq test0719

end NavierStokes.Nonuniqueness.Exact.November.Strain
