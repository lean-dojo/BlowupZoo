/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries000
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries001

/-!
# The rows 0 to 7 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `0` to `7` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row.

## Main results

* `test0000` to `test0007` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests000_spec` (one example): `rowTest j` passes for the rows `0` to `7`.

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

/-- The test of the row `0` passes on the stored numbers of the rows `0` and `1`
(the row `1` is the neighbour on both sides, by reflection):
the guard and the second differences. -/
theorem test0000 : innerTest entries0001 entries0000 entries0001 = true := by
  cega

/-- The test of the row `1` passes on the stored numbers of the rows `0`, `1`, `2`:
the guard and the second differences. -/
theorem test0001 : innerTest entries0000 entries0001 entries0002 = true := by
  cega

/-- The test of the row `2` passes on the stored numbers of the rows `1`, `2`, `3`:
the guard and the second differences. -/
theorem test0002 : innerTest entries0001 entries0002 entries0003 = true := by
  cega

/-- The test of the row `3` passes on the stored numbers of the rows `2`, `3`, `4`:
the guard and the second differences. -/
theorem test0003 : innerTest entries0002 entries0003 entries0004 = true := by
  cega

/-- The test of the row `4` passes on the stored numbers of the rows `3`, `4`, `5`:
the guard and the second differences. -/
theorem test0004 : innerTest entries0003 entries0004 entries0005 = true := by
  cega

/-- The test of the row `5` passes on the stored numbers of the rows `4`, `5`, `6`:
the guard and the second differences. -/
theorem test0005 : innerTest entries0004 entries0005 entries0006 = true := by
  cega

/-- The test of the row `6` passes on the stored numbers of the rows `5`, `6`, `7`:
the guard and the second differences. -/
theorem test0006 : innerTest entries0005 entries0006 entries0007 = true := by
  cega

/-- The test of the row `7` passes on the stored numbers of the rows `6`, `7`, `8`:
the guard and the second differences. -/
theorem test0007 : innerTest entries0006 entries0007 entries0008 = true := by
  cega

/-- The test `rowTest j` passes for `0 ≤ j ≤ 7`. -/
theorem tests000_spec (j : ℕ) (ha : 0 ≤ j) (hb : j ≤ 7) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0001_eq
      entries0000_eq entries0001_eq test0000
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0000_eq
      entries0001_eq entries0002_eq test0001
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0001_eq
      entries0002_eq entries0003_eq test0002
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0002_eq
      entries0003_eq entries0004_eq test0003
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0003_eq
      entries0004_eq entries0005_eq test0004
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0004_eq
      entries0005_eq entries0006_eq test0005
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0005_eq
      entries0006_eq entries0007_eq test0006
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0006_eq
      entries0007_eq entries0008_eq test0007

end NavierStokes.Nonuniqueness.Exact.November.Strain
