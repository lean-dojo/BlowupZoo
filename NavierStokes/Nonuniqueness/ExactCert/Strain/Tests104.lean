/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries103
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries104
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries105
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests096

/-!
# The rows 832 to 839 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `832` to `839` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0832` to `test0839` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests104_spec` (one example): `rowTest j` passes for the rows `832` to `839`.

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

/-- The test of the row `832` passes on the stored numbers of the rows `831`, `832`, `833`:
the guard and the second differences. -/
theorem test0832 : innerTest entries0831 entries0832 entries0833 = true := by
  cega

/-- The test of the row `833` passes on the stored numbers of the rows `832`, `833`, `834`:
the guard and the second differences. -/
theorem test0833 : innerTest entries0832 entries0833 entries0834 = true := by
  cega

/-- The test of the row `834` passes on the stored numbers of the rows `833`, `834`, `835`:
the guard and the second differences. -/
theorem test0834 : innerTest entries0833 entries0834 entries0835 = true := by
  cega

/-- The test of the row `835` passes on the stored numbers of the rows `834`, `835`, `836`:
the guard and the second differences. -/
theorem test0835 : innerTest entries0834 entries0835 entries0836 = true := by
  cega

/-- The test of the row `836` passes on the stored numbers of the rows `835`, `836`, `837`:
the guard and the second differences. -/
theorem test0836 : innerTest entries0835 entries0836 entries0837 = true := by
  cega

/-- The test of the row `837` passes on the stored numbers of the rows `836`, `837`, `838`:
the guard and the second differences. -/
theorem test0837 : innerTest entries0836 entries0837 entries0838 = true := by
  cega

/-- The test of the row `838` passes on the stored numbers of the rows `837`, `838`, `839`:
the guard and the second differences. -/
theorem test0838 : innerTest entries0837 entries0838 entries0839 = true := by
  cega

/-- The test of the row `839` passes on the stored numbers of the rows `838`, `839`, `840`:
the guard and the second differences. -/
theorem test0839 : innerTest entries0838 entries0839 entries0840 = true := by
  cega

/-- The test `rowTest j` passes for `832 ≤ j ≤ 839`. -/
theorem tests104_spec (j : ℕ) (ha : 832 ≤ j) (hb : j ≤ 839) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0831_eq
      entries0832_eq entries0833_eq test0832
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0832_eq
      entries0833_eq entries0834_eq test0833
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0833_eq
      entries0834_eq entries0835_eq test0834
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0834_eq
      entries0835_eq entries0836_eq test0835
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0835_eq
      entries0836_eq entries0837_eq test0836
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0836_eq
      entries0837_eq entries0838_eq test0837
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0837_eq
      entries0838_eq entries0839_eq test0838
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0838_eq
      entries0839_eq entries0840_eq test0839

end NavierStokes.Nonuniqueness.Exact.November.Strain
