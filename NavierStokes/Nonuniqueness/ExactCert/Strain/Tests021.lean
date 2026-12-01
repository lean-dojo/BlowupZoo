/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries020
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries021
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries022
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests013

/-!
# The rows 168 to 175 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `168` to `175` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0168` to `test0175` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests021_spec` (one example): `rowTest j` passes for the rows `168` to `175`.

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

/-- The test of the row `168` passes on the stored numbers of the rows `167`, `168`, `169`:
the guard and the second differences. -/
theorem test0168 : innerTest entries0167 entries0168 entries0169 = true := by
  cega

/-- The test of the row `169` passes on the stored numbers of the rows `168`, `169`, `170`:
the guard and the second differences. -/
theorem test0169 : innerTest entries0168 entries0169 entries0170 = true := by
  cega

/-- The test of the row `170` passes on the stored numbers of the rows `169`, `170`, `171`:
the guard and the second differences. -/
theorem test0170 : innerTest entries0169 entries0170 entries0171 = true := by
  cega

/-- The test of the row `171` passes on the stored numbers of the rows `170`, `171`, `172`:
the guard and the second differences. -/
theorem test0171 : innerTest entries0170 entries0171 entries0172 = true := by
  cega

/-- The test of the row `172` passes on the stored numbers of the rows `171`, `172`, `173`:
the guard and the second differences. -/
theorem test0172 : innerTest entries0171 entries0172 entries0173 = true := by
  cega

/-- The test of the row `173` passes on the stored numbers of the rows `172`, `173`, `174`:
the guard and the second differences. -/
theorem test0173 : innerTest entries0172 entries0173 entries0174 = true := by
  cega

/-- The test of the row `174` passes on the stored numbers of the rows `173`, `174`, `175`:
the guard and the second differences. -/
theorem test0174 : innerTest entries0173 entries0174 entries0175 = true := by
  cega

/-- The test of the row `175` passes on the stored numbers of the rows `174`, `175`, `176`:
the guard and the second differences. -/
theorem test0175 : innerTest entries0174 entries0175 entries0176 = true := by
  cega

/-- The test `rowTest j` passes for `168 ≤ j ≤ 175`. -/
theorem tests021_spec (j : ℕ) (ha : 168 ≤ j) (hb : j ≤ 175) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0167_eq
      entries0168_eq entries0169_eq test0168
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0168_eq
      entries0169_eq entries0170_eq test0169
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0169_eq
      entries0170_eq entries0171_eq test0170
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0170_eq
      entries0171_eq entries0172_eq test0171
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0171_eq
      entries0172_eq entries0173_eq test0172
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0172_eq
      entries0173_eq entries0174_eq test0173
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0173_eq
      entries0174_eq entries0175_eq test0174
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0174_eq
      entries0175_eq entries0176_eq test0175

end NavierStokes.Nonuniqueness.Exact.November.Strain
