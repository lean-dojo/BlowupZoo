/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries006
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries007
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries008

/-!
# The rows 56 to 63 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `56` to `63` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row.

## Main results

* `test0056` to `test0063` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests007_spec` (one example): `rowTest j` passes for the rows `56` to `63`.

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

/-- The test of the row `56` passes on the stored numbers of the rows `55`, `56`, `57`:
the guard and the second differences. -/
theorem test0056 : innerTest entries0055 entries0056 entries0057 = true := by
  cega

/-- The test of the row `57` passes on the stored numbers of the rows `56`, `57`, `58`:
the guard and the second differences. -/
theorem test0057 : innerTest entries0056 entries0057 entries0058 = true := by
  cega

/-- The test of the row `58` passes on the stored numbers of the rows `57`, `58`, `59`:
the guard and the second differences. -/
theorem test0058 : innerTest entries0057 entries0058 entries0059 = true := by
  cega

/-- The test of the row `59` passes on the stored numbers of the rows `58`, `59`, `60`:
the guard and the second differences. -/
theorem test0059 : innerTest entries0058 entries0059 entries0060 = true := by
  cega

/-- The test of the row `60` passes on the stored numbers of the rows `59`, `60`, `61`:
the guard and the second differences. -/
theorem test0060 : innerTest entries0059 entries0060 entries0061 = true := by
  cega

/-- The test of the row `61` passes on the stored numbers of the rows `60`, `61`, `62`:
the guard and the second differences. -/
theorem test0061 : innerTest entries0060 entries0061 entries0062 = true := by
  cega

/-- The test of the row `62` passes on the stored numbers of the rows `61`, `62`, `63`:
the guard and the second differences. -/
theorem test0062 : innerTest entries0061 entries0062 entries0063 = true := by
  cega

/-- The test of the row `63` passes on the stored numbers of the rows `62`, `63`, `64`:
the guard and the second differences. -/
theorem test0063 : innerTest entries0062 entries0063 entries0064 = true := by
  cega

/-- The test `rowTest j` passes for `56 ≤ j ≤ 63`. -/
theorem tests007_spec (j : ℕ) (ha : 56 ≤ j) (hb : j ≤ 63) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0055_eq
      entries0056_eq entries0057_eq test0056
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0056_eq
      entries0057_eq entries0058_eq test0057
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0057_eq
      entries0058_eq entries0059_eq test0058
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0058_eq
      entries0059_eq entries0060_eq test0059
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0059_eq
      entries0060_eq entries0061_eq test0060
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0060_eq
      entries0061_eq entries0062_eq test0061
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0061_eq
      entries0062_eq entries0063_eq test0062
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0062_eq
      entries0063_eq entries0064_eq test0063

end NavierStokes.Nonuniqueness.Exact.November.Strain
