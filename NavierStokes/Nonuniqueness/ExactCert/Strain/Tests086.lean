/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries085
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries086
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries087
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests078

/-!
# The rows 688 to 695 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `688` to `695` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0688` to `test0695` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests086_spec` (one example): `rowTest j` passes for the rows `688` to `695`.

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

/-- The test of the row `688` passes on the stored numbers of the rows `687`, `688`, `689`:
the guard and the second differences. -/
theorem test0688 : innerTest entries0687 entries0688 entries0689 = true := by
  cega

/-- The test of the row `689` passes on the stored numbers of the rows `688`, `689`, `690`:
the guard and the second differences. -/
theorem test0689 : innerTest entries0688 entries0689 entries0690 = true := by
  cega

/-- The test of the row `690` passes on the stored numbers of the rows `689`, `690`, `691`:
the guard and the second differences. -/
theorem test0690 : innerTest entries0689 entries0690 entries0691 = true := by
  cega

/-- The test of the row `691` passes on the stored numbers of the rows `690`, `691`, `692`:
the guard and the second differences. -/
theorem test0691 : innerTest entries0690 entries0691 entries0692 = true := by
  cega

/-- The test of the row `692` passes on the stored numbers of the rows `691`, `692`, `693`:
the guard and the second differences. -/
theorem test0692 : innerTest entries0691 entries0692 entries0693 = true := by
  cega

/-- The test of the row `693` passes on the stored numbers of the rows `692`, `693`, `694`:
the guard and the second differences. -/
theorem test0693 : innerTest entries0692 entries0693 entries0694 = true := by
  cega

/-- The test of the row `694` passes on the stored numbers of the rows `693`, `694`, `695`:
the guard and the second differences. -/
theorem test0694 : innerTest entries0693 entries0694 entries0695 = true := by
  cega

/-- The test of the row `695` passes on the stored numbers of the rows `694`, `695`, `696`:
the guard and the second differences. -/
theorem test0695 : innerTest entries0694 entries0695 entries0696 = true := by
  cega

/-- The test `rowTest j` passes for `688 ≤ j ≤ 695`. -/
theorem tests086_spec (j : ℕ) (ha : 688 ≤ j) (hb : j ≤ 695) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0687_eq
      entries0688_eq entries0689_eq test0688
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0688_eq
      entries0689_eq entries0690_eq test0689
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0689_eq
      entries0690_eq entries0691_eq test0690
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0690_eq
      entries0691_eq entries0692_eq test0691
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0691_eq
      entries0692_eq entries0693_eq test0692
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0692_eq
      entries0693_eq entries0694_eq test0693
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0693_eq
      entries0694_eq entries0695_eq test0694
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0694_eq
      entries0695_eq entries0696_eq test0695

end NavierStokes.Nonuniqueness.Exact.November.Strain
