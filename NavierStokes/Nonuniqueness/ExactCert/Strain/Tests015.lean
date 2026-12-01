/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries014
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries015
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries016
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests007

/-!
# The rows 120 to 127 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `120` to `127` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0120` to `test0127` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests015_spec` (one example): `rowTest j` passes for the rows `120` to `127`.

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

/-- The test of the row `120` passes on the stored numbers of the rows `119`, `120`, `121`:
the guard and the second differences. -/
theorem test0120 : innerTest entries0119 entries0120 entries0121 = true := by
  cega

/-- The test of the row `121` passes on the stored numbers of the rows `120`, `121`, `122`:
the guard and the second differences. -/
theorem test0121 : innerTest entries0120 entries0121 entries0122 = true := by
  cega

/-- The test of the row `122` passes on the stored numbers of the rows `121`, `122`, `123`:
the guard and the second differences. -/
theorem test0122 : innerTest entries0121 entries0122 entries0123 = true := by
  cega

/-- The test of the row `123` passes on the stored numbers of the rows `122`, `123`, `124`:
the guard and the second differences. -/
theorem test0123 : innerTest entries0122 entries0123 entries0124 = true := by
  cega

/-- The test of the row `124` passes on the stored numbers of the rows `123`, `124`, `125`:
the guard and the second differences. -/
theorem test0124 : innerTest entries0123 entries0124 entries0125 = true := by
  cega

/-- The test of the row `125` passes on the stored numbers of the rows `124`, `125`, `126`:
the guard and the second differences. -/
theorem test0125 : innerTest entries0124 entries0125 entries0126 = true := by
  cega

/-- The test of the row `126` passes on the stored numbers of the rows `125`, `126`, `127`:
the guard and the second differences. -/
theorem test0126 : innerTest entries0125 entries0126 entries0127 = true := by
  cega

/-- The test of the row `127` passes on the stored numbers of the rows `126`, `127`, `128`:
the guard and the second differences. -/
theorem test0127 : innerTest entries0126 entries0127 entries0128 = true := by
  cega

/-- The test `rowTest j` passes for `120 ≤ j ≤ 127`. -/
theorem tests015_spec (j : ℕ) (ha : 120 ≤ j) (hb : j ≤ 127) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0119_eq
      entries0120_eq entries0121_eq test0120
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0120_eq
      entries0121_eq entries0122_eq test0121
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0121_eq
      entries0122_eq entries0123_eq test0122
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0122_eq
      entries0123_eq entries0124_eq test0123
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0123_eq
      entries0124_eq entries0125_eq test0124
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0124_eq
      entries0125_eq entries0126_eq test0125
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0125_eq
      entries0126_eq entries0127_eq test0126
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0126_eq
      entries0127_eq entries0128_eq test0127

end NavierStokes.Nonuniqueness.Exact.November.Strain
