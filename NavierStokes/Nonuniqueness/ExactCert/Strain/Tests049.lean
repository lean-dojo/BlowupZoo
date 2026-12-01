/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries048
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries049
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries050
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests041

/-!
# The rows 392 to 399 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `392` to `399` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0392` to `test0399` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests049_spec` (one example): `rowTest j` passes for the rows `392` to `399`.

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

/-- The test of the row `392` passes on the stored numbers of the rows `391`, `392`, `393`:
the guard and the second differences. -/
theorem test0392 : innerTest entries0391 entries0392 entries0393 = true := by
  cega

/-- The test of the row `393` passes on the stored numbers of the rows `392`, `393`, `394`:
the guard and the second differences. -/
theorem test0393 : innerTest entries0392 entries0393 entries0394 = true := by
  cega

/-- The test of the row `394` passes on the stored numbers of the rows `393`, `394`, `395`:
the guard and the second differences. -/
theorem test0394 : innerTest entries0393 entries0394 entries0395 = true := by
  cega

/-- The test of the row `395` passes on the stored numbers of the rows `394`, `395`, `396`:
the guard and the second differences. -/
theorem test0395 : innerTest entries0394 entries0395 entries0396 = true := by
  cega

/-- The test of the row `396` passes on the stored numbers of the rows `395`, `396`, `397`:
the guard and the second differences. -/
theorem test0396 : innerTest entries0395 entries0396 entries0397 = true := by
  cega

/-- The test of the row `397` passes on the stored numbers of the rows `396`, `397`, `398`:
the guard and the second differences. -/
theorem test0397 : innerTest entries0396 entries0397 entries0398 = true := by
  cega

/-- The test of the row `398` passes on the stored numbers of the rows `397`, `398`, `399`:
the guard and the second differences. -/
theorem test0398 : innerTest entries0397 entries0398 entries0399 = true := by
  cega

/-- The test of the row `399` passes on the stored numbers of the rows `398`, `399`, `400`:
the guard and the second differences. -/
theorem test0399 : innerTest entries0398 entries0399 entries0400 = true := by
  cega

/-- The test `rowTest j` passes for `392 ≤ j ≤ 399`. -/
theorem tests049_spec (j : ℕ) (ha : 392 ≤ j) (hb : j ≤ 399) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0391_eq
      entries0392_eq entries0393_eq test0392
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0392_eq
      entries0393_eq entries0394_eq test0393
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0393_eq
      entries0394_eq entries0395_eq test0394
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0394_eq
      entries0395_eq entries0396_eq test0395
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0395_eq
      entries0396_eq entries0397_eq test0396
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0396_eq
      entries0397_eq entries0398_eq test0397
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0397_eq
      entries0398_eq entries0399_eq test0398
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0398_eq
      entries0399_eq entries0400_eq test0399

end NavierStokes.Nonuniqueness.Exact.November.Strain
