/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries003
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries004
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries005

/-!
# The rows 32 to 39 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `32` to `39` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row.

## Main results

* `test0032` to `test0039` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests004_spec` (one example): `rowTest j` passes for the rows `32` to `39`.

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

/-- The test of the row `32` passes on the stored numbers of the rows `31`, `32`, `33`:
the guard and the second differences. -/
theorem test0032 : innerTest entries0031 entries0032 entries0033 = true := by
  cega

/-- The test of the row `33` passes on the stored numbers of the rows `32`, `33`, `34`:
the guard and the second differences. -/
theorem test0033 : innerTest entries0032 entries0033 entries0034 = true := by
  cega

/-- The test of the row `34` passes on the stored numbers of the rows `33`, `34`, `35`:
the guard and the second differences. -/
theorem test0034 : innerTest entries0033 entries0034 entries0035 = true := by
  cega

/-- The test of the row `35` passes on the stored numbers of the rows `34`, `35`, `36`:
the guard and the second differences. -/
theorem test0035 : innerTest entries0034 entries0035 entries0036 = true := by
  cega

/-- The test of the row `36` passes on the stored numbers of the rows `35`, `36`, `37`:
the guard and the second differences. -/
theorem test0036 : innerTest entries0035 entries0036 entries0037 = true := by
  cega

/-- The test of the row `37` passes on the stored numbers of the rows `36`, `37`, `38`:
the guard and the second differences. -/
theorem test0037 : innerTest entries0036 entries0037 entries0038 = true := by
  cega

/-- The test of the row `38` passes on the stored numbers of the rows `37`, `38`, `39`:
the guard and the second differences. -/
theorem test0038 : innerTest entries0037 entries0038 entries0039 = true := by
  cega

/-- The test of the row `39` passes on the stored numbers of the rows `38`, `39`, `40`:
the guard and the second differences. -/
theorem test0039 : innerTest entries0038 entries0039 entries0040 = true := by
  cega

/-- The test `rowTest j` passes for `32 ≤ j ≤ 39`. -/
theorem tests004_spec (j : ℕ) (ha : 32 ≤ j) (hb : j ≤ 39) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0031_eq
      entries0032_eq entries0033_eq test0032
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0032_eq
      entries0033_eq entries0034_eq test0033
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0033_eq
      entries0034_eq entries0035_eq test0034
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0034_eq
      entries0035_eq entries0036_eq test0035
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0035_eq
      entries0036_eq entries0037_eq test0036
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0036_eq
      entries0037_eq entries0038_eq test0037
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0037_eq
      entries0038_eq entries0039_eq test0038
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0038_eq
      entries0039_eq entries0040_eq test0039

end NavierStokes.Nonuniqueness.Exact.November.Strain
