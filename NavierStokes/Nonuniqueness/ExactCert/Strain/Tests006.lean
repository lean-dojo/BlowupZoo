/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries005
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries006
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries007

/-!
# The rows 48 to 55 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `48` to `55` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row.

## Main results

* `test0048` to `test0055` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests006_spec` (one example): `rowTest j` passes for the rows `48` to `55`.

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

/-- The test of the row `48` passes on the stored numbers of the rows `47`, `48`, `49`:
the guard and the second differences. -/
theorem test0048 : innerTest entries0047 entries0048 entries0049 = true := by
  cega

/-- The test of the row `49` passes on the stored numbers of the rows `48`, `49`, `50`:
the guard and the second differences. -/
theorem test0049 : innerTest entries0048 entries0049 entries0050 = true := by
  cega

/-- The test of the row `50` passes on the stored numbers of the rows `49`, `50`, `51`:
the guard and the second differences. -/
theorem test0050 : innerTest entries0049 entries0050 entries0051 = true := by
  cega

/-- The test of the row `51` passes on the stored numbers of the rows `50`, `51`, `52`:
the guard and the second differences. -/
theorem test0051 : innerTest entries0050 entries0051 entries0052 = true := by
  cega

/-- The test of the row `52` passes on the stored numbers of the rows `51`, `52`, `53`:
the guard and the second differences. -/
theorem test0052 : innerTest entries0051 entries0052 entries0053 = true := by
  cega

/-- The test of the row `53` passes on the stored numbers of the rows `52`, `53`, `54`:
the guard and the second differences. -/
theorem test0053 : innerTest entries0052 entries0053 entries0054 = true := by
  cega

/-- The test of the row `54` passes on the stored numbers of the rows `53`, `54`, `55`:
the guard and the second differences. -/
theorem test0054 : innerTest entries0053 entries0054 entries0055 = true := by
  cega

/-- The test of the row `55` passes on the stored numbers of the rows `54`, `55`, `56`:
the guard and the second differences. -/
theorem test0055 : innerTest entries0054 entries0055 entries0056 = true := by
  cega

/-- The test `rowTest j` passes for `48 ≤ j ≤ 55`. -/
theorem tests006_spec (j : ℕ) (ha : 48 ≤ j) (hb : j ≤ 55) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0047_eq
      entries0048_eq entries0049_eq test0048
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0048_eq
      entries0049_eq entries0050_eq test0049
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0049_eq
      entries0050_eq entries0051_eq test0050
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0050_eq
      entries0051_eq entries0052_eq test0051
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0051_eq
      entries0052_eq entries0053_eq test0052
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0052_eq
      entries0053_eq entries0054_eq test0053
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0053_eq
      entries0054_eq entries0055_eq test0054
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0054_eq
      entries0055_eq entries0056_eq test0055

end NavierStokes.Nonuniqueness.Exact.November.Strain
