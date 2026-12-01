/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries004
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries005
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries006

/-!
# The rows 40 to 47 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `40` to `47` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row.

## Main results

* `test0040` to `test0047` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests005_spec` (one example): `rowTest j` passes for the rows `40` to `47`.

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

/-- The test of the row `40` passes on the stored numbers of the rows `39`, `40`, `41`:
the guard and the second differences. -/
theorem test0040 : innerTest entries0039 entries0040 entries0041 = true := by
  cega

/-- The test of the row `41` passes on the stored numbers of the rows `40`, `41`, `42`:
the guard and the second differences. -/
theorem test0041 : innerTest entries0040 entries0041 entries0042 = true := by
  cega

/-- The test of the row `42` passes on the stored numbers of the rows `41`, `42`, `43`:
the guard and the second differences. -/
theorem test0042 : innerTest entries0041 entries0042 entries0043 = true := by
  cega

/-- The test of the row `43` passes on the stored numbers of the rows `42`, `43`, `44`:
the guard and the second differences. -/
theorem test0043 : innerTest entries0042 entries0043 entries0044 = true := by
  cega

/-- The test of the row `44` passes on the stored numbers of the rows `43`, `44`, `45`:
the guard and the second differences. -/
theorem test0044 : innerTest entries0043 entries0044 entries0045 = true := by
  cega

/-- The test of the row `45` passes on the stored numbers of the rows `44`, `45`, `46`:
the guard and the second differences. -/
theorem test0045 : innerTest entries0044 entries0045 entries0046 = true := by
  cega

/-- The test of the row `46` passes on the stored numbers of the rows `45`, `46`, `47`:
the guard and the second differences. -/
theorem test0046 : innerTest entries0045 entries0046 entries0047 = true := by
  cega

/-- The test of the row `47` passes on the stored numbers of the rows `46`, `47`, `48`:
the guard and the second differences. -/
theorem test0047 : innerTest entries0046 entries0047 entries0048 = true := by
  cega

/-- The test `rowTest j` passes for `40 ≤ j ≤ 47`. -/
theorem tests005_spec (j : ℕ) (ha : 40 ≤ j) (hb : j ≤ 47) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0039_eq
      entries0040_eq entries0041_eq test0040
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0040_eq
      entries0041_eq entries0042_eq test0041
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0041_eq
      entries0042_eq entries0043_eq test0042
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0042_eq
      entries0043_eq entries0044_eq test0043
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0043_eq
      entries0044_eq entries0045_eq test0044
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0044_eq
      entries0045_eq entries0046_eq test0045
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0045_eq
      entries0046_eq entries0047_eq test0046
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0046_eq
      entries0047_eq entries0048_eq test0047

end NavierStokes.Nonuniqueness.Exact.November.Strain
