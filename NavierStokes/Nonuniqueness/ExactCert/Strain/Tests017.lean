/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries016
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries017
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries018
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests009

/-!
# The rows 136 to 143 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `136` to `143` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0136` to `test0143` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests017_spec` (one example): `rowTest j` passes for the rows `136` to `143`.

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

/-- The test of the row `136` passes on the stored numbers of the rows `135`, `136`, `137`:
the guard and the second differences. -/
theorem test0136 : innerTest entries0135 entries0136 entries0137 = true := by
  cega

/-- The test of the row `137` passes on the stored numbers of the rows `136`, `137`, `138`:
the guard and the second differences. -/
theorem test0137 : innerTest entries0136 entries0137 entries0138 = true := by
  cega

/-- The test of the row `138` passes on the stored numbers of the rows `137`, `138`, `139`:
the guard and the second differences. -/
theorem test0138 : innerTest entries0137 entries0138 entries0139 = true := by
  cega

/-- The test of the row `139` passes on the stored numbers of the rows `138`, `139`, `140`:
the guard and the second differences. -/
theorem test0139 : innerTest entries0138 entries0139 entries0140 = true := by
  cega

/-- The test of the row `140` passes on the stored numbers of the rows `139`, `140`, `141`:
the guard and the second differences. -/
theorem test0140 : innerTest entries0139 entries0140 entries0141 = true := by
  cega

/-- The test of the row `141` passes on the stored numbers of the rows `140`, `141`, `142`:
the guard and the second differences. -/
theorem test0141 : innerTest entries0140 entries0141 entries0142 = true := by
  cega

/-- The test of the row `142` passes on the stored numbers of the rows `141`, `142`, `143`:
the guard and the second differences. -/
theorem test0142 : innerTest entries0141 entries0142 entries0143 = true := by
  cega

/-- The test of the row `143` passes on the stored numbers of the rows `142`, `143`, `144`:
the guard and the second differences. -/
theorem test0143 : innerTest entries0142 entries0143 entries0144 = true := by
  cega

/-- The test `rowTest j` passes for `136 ≤ j ≤ 143`. -/
theorem tests017_spec (j : ℕ) (ha : 136 ≤ j) (hb : j ≤ 143) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0135_eq
      entries0136_eq entries0137_eq test0136
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0136_eq
      entries0137_eq entries0138_eq test0137
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0137_eq
      entries0138_eq entries0139_eq test0138
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0138_eq
      entries0139_eq entries0140_eq test0139
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0139_eq
      entries0140_eq entries0141_eq test0140
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0140_eq
      entries0141_eq entries0142_eq test0141
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0141_eq
      entries0142_eq entries0143_eq test0142
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0142_eq
      entries0143_eq entries0144_eq test0143

end NavierStokes.Nonuniqueness.Exact.November.Strain
