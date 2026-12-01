/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries008
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries009
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries010
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests001

/-!
# The rows 72 to 79 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `72` to `79` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0072` to `test0079` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests009_spec` (one example): `rowTest j` passes for the rows `72` to `79`.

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

/-- The test of the row `72` passes on the stored numbers of the rows `71`, `72`, `73`:
the guard and the second differences. -/
theorem test0072 : innerTest entries0071 entries0072 entries0073 = true := by
  cega

/-- The test of the row `73` passes on the stored numbers of the rows `72`, `73`, `74`:
the guard and the second differences. -/
theorem test0073 : innerTest entries0072 entries0073 entries0074 = true := by
  cega

/-- The test of the row `74` passes on the stored numbers of the rows `73`, `74`, `75`:
the guard and the second differences. -/
theorem test0074 : innerTest entries0073 entries0074 entries0075 = true := by
  cega

/-- The test of the row `75` passes on the stored numbers of the rows `74`, `75`, `76`:
the guard and the second differences. -/
theorem test0075 : innerTest entries0074 entries0075 entries0076 = true := by
  cega

/-- The test of the row `76` passes on the stored numbers of the rows `75`, `76`, `77`:
the guard and the second differences. -/
theorem test0076 : innerTest entries0075 entries0076 entries0077 = true := by
  cega

/-- The test of the row `77` passes on the stored numbers of the rows `76`, `77`, `78`:
the guard and the second differences. -/
theorem test0077 : innerTest entries0076 entries0077 entries0078 = true := by
  cega

/-- The test of the row `78` passes on the stored numbers of the rows `77`, `78`, `79`:
the guard and the second differences. -/
theorem test0078 : innerTest entries0077 entries0078 entries0079 = true := by
  cega

/-- The test of the row `79` passes on the stored numbers of the rows `78`, `79`, `80`:
the guard and the second differences. -/
theorem test0079 : innerTest entries0078 entries0079 entries0080 = true := by
  cega

/-- The test `rowTest j` passes for `72 ≤ j ≤ 79`. -/
theorem tests009_spec (j : ℕ) (ha : 72 ≤ j) (hb : j ≤ 79) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0071_eq
      entries0072_eq entries0073_eq test0072
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0072_eq
      entries0073_eq entries0074_eq test0073
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0073_eq
      entries0074_eq entries0075_eq test0074
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0074_eq
      entries0075_eq entries0076_eq test0075
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0075_eq
      entries0076_eq entries0077_eq test0076
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0076_eq
      entries0077_eq entries0078_eq test0077
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0077_eq
      entries0078_eq entries0079_eq test0078
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0078_eq
      entries0079_eq entries0080_eq test0079

end NavierStokes.Nonuniqueness.Exact.November.Strain
