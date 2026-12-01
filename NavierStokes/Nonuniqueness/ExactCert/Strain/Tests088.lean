/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries087
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries088
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries089
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests080

/-!
# The rows 704 to 711 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `704` to `711` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0704` to `test0711` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests088_spec` (one example): `rowTest j` passes for the rows `704` to `711`.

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

/-- The test of the row `704` passes on the stored numbers of the rows `703`, `704`, `705`:
the guard and the second differences. -/
theorem test0704 : innerTest entries0703 entries0704 entries0705 = true := by
  cega

/-- The test of the row `705` passes on the stored numbers of the rows `704`, `705`, `706`:
the guard and the second differences. -/
theorem test0705 : innerTest entries0704 entries0705 entries0706 = true := by
  cega

/-- The test of the row `706` passes on the stored numbers of the rows `705`, `706`, `707`:
the guard and the second differences. -/
theorem test0706 : innerTest entries0705 entries0706 entries0707 = true := by
  cega

/-- The test of the row `707` passes on the stored numbers of the rows `706`, `707`, `708`:
the guard and the second differences. -/
theorem test0707 : innerTest entries0706 entries0707 entries0708 = true := by
  cega

/-- The test of the row `708` passes on the stored numbers of the rows `707`, `708`, `709`:
the guard and the second differences. -/
theorem test0708 : innerTest entries0707 entries0708 entries0709 = true := by
  cega

/-- The test of the row `709` passes on the stored numbers of the rows `708`, `709`, `710`:
the guard and the second differences. -/
theorem test0709 : innerTest entries0708 entries0709 entries0710 = true := by
  cega

/-- The test of the row `710` passes on the stored numbers of the rows `709`, `710`, `711`:
the guard and the second differences. -/
theorem test0710 : innerTest entries0709 entries0710 entries0711 = true := by
  cega

/-- The test of the row `711` passes on the stored numbers of the rows `710`, `711`, `712`:
the guard and the second differences. -/
theorem test0711 : innerTest entries0710 entries0711 entries0712 = true := by
  cega

/-- The test `rowTest j` passes for `704 ≤ j ≤ 711`. -/
theorem tests088_spec (j : ℕ) (ha : 704 ≤ j) (hb : j ≤ 711) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0703_eq
      entries0704_eq entries0705_eq test0704
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0704_eq
      entries0705_eq entries0706_eq test0705
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0705_eq
      entries0706_eq entries0707_eq test0706
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0706_eq
      entries0707_eq entries0708_eq test0707
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0707_eq
      entries0708_eq entries0709_eq test0708
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0708_eq
      entries0709_eq entries0710_eq test0709
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0709_eq
      entries0710_eq entries0711_eq test0710
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0710_eq
      entries0711_eq entries0712_eq test0711

end NavierStokes.Nonuniqueness.Exact.November.Strain
