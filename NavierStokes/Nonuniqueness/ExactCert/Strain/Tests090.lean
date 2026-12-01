/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries089
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries090
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries091
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests082

/-!
# The rows 720 to 727 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `720` to `727` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0720` to `test0727` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests090_spec` (one example): `rowTest j` passes for the rows `720` to `727`.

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

/-- The test of the row `720` passes on the stored numbers of the rows `719`, `720`, `721`:
the guard and the second differences. -/
theorem test0720 : innerTest entries0719 entries0720 entries0721 = true := by
  cega

/-- The test of the row `721` passes on the stored numbers of the rows `720`, `721`, `722`:
the guard and the second differences. -/
theorem test0721 : innerTest entries0720 entries0721 entries0722 = true := by
  cega

/-- The test of the row `722` passes on the stored numbers of the rows `721`, `722`, `723`:
the guard and the second differences. -/
theorem test0722 : innerTest entries0721 entries0722 entries0723 = true := by
  cega

/-- The test of the row `723` passes on the stored numbers of the rows `722`, `723`, `724`:
the guard and the second differences. -/
theorem test0723 : innerTest entries0722 entries0723 entries0724 = true := by
  cega

/-- The test of the row `724` passes on the stored numbers of the rows `723`, `724`, `725`:
the guard and the second differences. -/
theorem test0724 : innerTest entries0723 entries0724 entries0725 = true := by
  cega

/-- The test of the row `725` passes on the stored numbers of the rows `724`, `725`, `726`:
the guard and the second differences. -/
theorem test0725 : innerTest entries0724 entries0725 entries0726 = true := by
  cega

/-- The test of the row `726` passes on the stored numbers of the rows `725`, `726`, `727`:
the guard and the second differences. -/
theorem test0726 : innerTest entries0725 entries0726 entries0727 = true := by
  cega

/-- The test of the row `727` passes on the stored numbers of the rows `726`, `727`, `728`:
the guard and the second differences. -/
theorem test0727 : innerTest entries0726 entries0727 entries0728 = true := by
  cega

/-- The test `rowTest j` passes for `720 ≤ j ≤ 727`. -/
theorem tests090_spec (j : ℕ) (ha : 720 ≤ j) (hb : j ≤ 727) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0719_eq
      entries0720_eq entries0721_eq test0720
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0720_eq
      entries0721_eq entries0722_eq test0721
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0721_eq
      entries0722_eq entries0723_eq test0722
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0722_eq
      entries0723_eq entries0724_eq test0723
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0723_eq
      entries0724_eq entries0725_eq test0724
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0724_eq
      entries0725_eq entries0726_eq test0725
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0725_eq
      entries0726_eq entries0727_eq test0726
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0726_eq
      entries0727_eq entries0728_eq test0727

end NavierStokes.Nonuniqueness.Exact.November.Strain
