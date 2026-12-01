/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries102
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries103
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries104
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests095

/-!
# The rows 824 to 831 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `824` to `831` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0824` to `test0831` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests103_spec` (one example): `rowTest j` passes for the rows `824` to `831`.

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

/-- The test of the row `824` passes on the stored numbers of the rows `823`, `824`, `825`:
the guard and the second differences. -/
theorem test0824 : innerTest entries0823 entries0824 entries0825 = true := by
  cega

/-- The test of the row `825` passes on the stored numbers of the rows `824`, `825`, `826`:
the guard and the second differences. -/
theorem test0825 : innerTest entries0824 entries0825 entries0826 = true := by
  cega

/-- The test of the row `826` passes on the stored numbers of the rows `825`, `826`, `827`:
the guard and the second differences. -/
theorem test0826 : innerTest entries0825 entries0826 entries0827 = true := by
  cega

/-- The test of the row `827` passes on the stored numbers of the rows `826`, `827`, `828`:
the guard and the second differences. -/
theorem test0827 : innerTest entries0826 entries0827 entries0828 = true := by
  cega

/-- The test of the row `828` passes on the stored numbers of the rows `827`, `828`, `829`:
the guard and the second differences. -/
theorem test0828 : innerTest entries0827 entries0828 entries0829 = true := by
  cega

/-- The test of the row `829` passes on the stored numbers of the rows `828`, `829`, `830`:
the guard and the second differences. -/
theorem test0829 : innerTest entries0828 entries0829 entries0830 = true := by
  cega

/-- The test of the row `830` passes on the stored numbers of the rows `829`, `830`, `831`:
the guard and the second differences. -/
theorem test0830 : innerTest entries0829 entries0830 entries0831 = true := by
  cega

/-- The test of the row `831` passes on the stored numbers of the rows `830`, `831`, `832`:
the guard and the second differences. -/
theorem test0831 : innerTest entries0830 entries0831 entries0832 = true := by
  cega

/-- The test `rowTest j` passes for `824 ≤ j ≤ 831`. -/
theorem tests103_spec (j : ℕ) (ha : 824 ≤ j) (hb : j ≤ 831) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0823_eq
      entries0824_eq entries0825_eq test0824
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0824_eq
      entries0825_eq entries0826_eq test0825
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0825_eq
      entries0826_eq entries0827_eq test0826
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0826_eq
      entries0827_eq entries0828_eq test0827
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0827_eq
      entries0828_eq entries0829_eq test0828
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0828_eq
      entries0829_eq entries0830_eq test0829
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0829_eq
      entries0830_eq entries0831_eq test0830
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0830_eq
      entries0831_eq entries0832_eq test0831

end NavierStokes.Nonuniqueness.Exact.November.Strain
