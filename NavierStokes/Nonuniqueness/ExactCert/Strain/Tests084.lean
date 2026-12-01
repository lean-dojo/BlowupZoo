/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries083
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries084
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries085
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests076

/-!
# The rows 672 to 679 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `672` to `679` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0672` to `test0679` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests084_spec` (one example): `rowTest j` passes for the rows `672` to `679`.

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

/-- The test of the row `672` passes on the stored numbers of the rows `671`, `672`, `673`:
the guard and the second differences. -/
theorem test0672 : innerTest entries0671 entries0672 entries0673 = true := by
  cega

/-- The test of the row `673` passes on the stored numbers of the rows `672`, `673`, `674`:
the guard and the second differences. -/
theorem test0673 : innerTest entries0672 entries0673 entries0674 = true := by
  cega

/-- The test of the row `674` passes on the stored numbers of the rows `673`, `674`, `675`:
the guard and the second differences. -/
theorem test0674 : innerTest entries0673 entries0674 entries0675 = true := by
  cega

/-- The test of the row `675` passes on the stored numbers of the rows `674`, `675`, `676`:
the guard and the second differences. -/
theorem test0675 : innerTest entries0674 entries0675 entries0676 = true := by
  cega

/-- The test of the row `676` passes on the stored numbers of the rows `675`, `676`, `677`:
the guard and the second differences. -/
theorem test0676 : innerTest entries0675 entries0676 entries0677 = true := by
  cega

/-- The test of the row `677` passes on the stored numbers of the rows `676`, `677`, `678`:
the guard and the second differences. -/
theorem test0677 : innerTest entries0676 entries0677 entries0678 = true := by
  cega

/-- The test of the row `678` passes on the stored numbers of the rows `677`, `678`, `679`:
the guard and the second differences. -/
theorem test0678 : innerTest entries0677 entries0678 entries0679 = true := by
  cega

/-- The test of the row `679` passes on the stored numbers of the rows `678`, `679`, `680`:
the guard and the second differences. -/
theorem test0679 : innerTest entries0678 entries0679 entries0680 = true := by
  cega

/-- The test `rowTest j` passes for `672 ≤ j ≤ 679`. -/
theorem tests084_spec (j : ℕ) (ha : 672 ≤ j) (hb : j ≤ 679) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0671_eq
      entries0672_eq entries0673_eq test0672
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0672_eq
      entries0673_eq entries0674_eq test0673
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0673_eq
      entries0674_eq entries0675_eq test0674
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0674_eq
      entries0675_eq entries0676_eq test0675
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0675_eq
      entries0676_eq entries0677_eq test0676
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0676_eq
      entries0677_eq entries0678_eq test0677
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0677_eq
      entries0678_eq entries0679_eq test0678
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0678_eq
      entries0679_eq entries0680_eq test0679

end NavierStokes.Nonuniqueness.Exact.November.Strain
