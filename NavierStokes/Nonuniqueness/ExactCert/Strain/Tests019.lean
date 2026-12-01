/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries018
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries019
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries020
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests011

/-!
# The rows 152 to 159 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `152` to `159` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0152` to `test0159` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests019_spec` (one example): `rowTest j` passes for the rows `152` to `159`.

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

/-- The test of the row `152` passes on the stored numbers of the rows `151`, `152`, `153`:
the guard and the second differences. -/
theorem test0152 : innerTest entries0151 entries0152 entries0153 = true := by
  cega

/-- The test of the row `153` passes on the stored numbers of the rows `152`, `153`, `154`:
the guard and the second differences. -/
theorem test0153 : innerTest entries0152 entries0153 entries0154 = true := by
  cega

/-- The test of the row `154` passes on the stored numbers of the rows `153`, `154`, `155`:
the guard and the second differences. -/
theorem test0154 : innerTest entries0153 entries0154 entries0155 = true := by
  cega

/-- The test of the row `155` passes on the stored numbers of the rows `154`, `155`, `156`:
the guard and the second differences. -/
theorem test0155 : innerTest entries0154 entries0155 entries0156 = true := by
  cega

/-- The test of the row `156` passes on the stored numbers of the rows `155`, `156`, `157`:
the guard and the second differences. -/
theorem test0156 : innerTest entries0155 entries0156 entries0157 = true := by
  cega

/-- The test of the row `157` passes on the stored numbers of the rows `156`, `157`, `158`:
the guard and the second differences. -/
theorem test0157 : innerTest entries0156 entries0157 entries0158 = true := by
  cega

/-- The test of the row `158` passes on the stored numbers of the rows `157`, `158`, `159`:
the guard and the second differences. -/
theorem test0158 : innerTest entries0157 entries0158 entries0159 = true := by
  cega

/-- The test of the row `159` passes on the stored numbers of the rows `158`, `159`, `160`:
the guard and the second differences. -/
theorem test0159 : innerTest entries0158 entries0159 entries0160 = true := by
  cega

/-- The test `rowTest j` passes for `152 ≤ j ≤ 159`. -/
theorem tests019_spec (j : ℕ) (ha : 152 ≤ j) (hb : j ≤ 159) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0151_eq
      entries0152_eq entries0153_eq test0152
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0152_eq
      entries0153_eq entries0154_eq test0153
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0153_eq
      entries0154_eq entries0155_eq test0154
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0154_eq
      entries0155_eq entries0156_eq test0155
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0155_eq
      entries0156_eq entries0157_eq test0156
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0156_eq
      entries0157_eq entries0158_eq test0157
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0157_eq
      entries0158_eq entries0159_eq test0158
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0158_eq
      entries0159_eq entries0160_eq test0159

end NavierStokes.Nonuniqueness.Exact.November.Strain
