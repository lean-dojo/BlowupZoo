/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries002
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries003
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries004

/-!
# The rows 24 to 31 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `24` to `31` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row.

## Main results

* `test0024` to `test0031` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests003_spec` (one example): `rowTest j` passes for the rows `24` to `31`.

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

/-- The test of the row `24` passes on the stored numbers of the rows `23`, `24`, `25`:
the guard and the second differences. -/
theorem test0024 : innerTest entries0023 entries0024 entries0025 = true := by
  cega

/-- The test of the row `25` passes on the stored numbers of the rows `24`, `25`, `26`:
the guard and the second differences. -/
theorem test0025 : innerTest entries0024 entries0025 entries0026 = true := by
  cega

/-- The test of the row `26` passes on the stored numbers of the rows `25`, `26`, `27`:
the guard and the second differences. -/
theorem test0026 : innerTest entries0025 entries0026 entries0027 = true := by
  cega

/-- The test of the row `27` passes on the stored numbers of the rows `26`, `27`, `28`:
the guard and the second differences. -/
theorem test0027 : innerTest entries0026 entries0027 entries0028 = true := by
  cega

/-- The test of the row `28` passes on the stored numbers of the rows `27`, `28`, `29`:
the guard and the second differences. -/
theorem test0028 : innerTest entries0027 entries0028 entries0029 = true := by
  cega

/-- The test of the row `29` passes on the stored numbers of the rows `28`, `29`, `30`:
the guard and the second differences. -/
theorem test0029 : innerTest entries0028 entries0029 entries0030 = true := by
  cega

/-- The test of the row `30` passes on the stored numbers of the rows `29`, `30`, `31`:
the guard and the second differences. -/
theorem test0030 : innerTest entries0029 entries0030 entries0031 = true := by
  cega

/-- The test of the row `31` passes on the stored numbers of the rows `30`, `31`, `32`:
the guard and the second differences. -/
theorem test0031 : innerTest entries0030 entries0031 entries0032 = true := by
  cega

/-- The test `rowTest j` passes for `24 ≤ j ≤ 31`. -/
theorem tests003_spec (j : ℕ) (ha : 24 ≤ j) (hb : j ≤ 31) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0023_eq
      entries0024_eq entries0025_eq test0024
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0024_eq
      entries0025_eq entries0026_eq test0025
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0025_eq
      entries0026_eq entries0027_eq test0026
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0026_eq
      entries0027_eq entries0028_eq test0027
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0027_eq
      entries0028_eq entries0029_eq test0028
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0028_eq
      entries0029_eq entries0030_eq test0029
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0029_eq
      entries0030_eq entries0031_eq test0030
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0030_eq
      entries0031_eq entries0032_eq test0031

end NavierStokes.Nonuniqueness.Exact.November.Strain
