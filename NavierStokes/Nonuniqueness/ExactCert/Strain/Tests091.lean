/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries090
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries091
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries092
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests083

/-!
# The rows 728 to 735 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `728` to `735` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0728` to `test0735` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests091_spec` (one example): `rowTest j` passes for the rows `728` to `735`.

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

/-- The test of the row `728` passes on the stored numbers of the rows `727`, `728`, `729`:
the guard and the second differences. -/
theorem test0728 : innerTest entries0727 entries0728 entries0729 = true := by
  cega

/-- The test of the row `729` passes on the stored numbers of the rows `728`, `729`, `730`:
the guard and the second differences. -/
theorem test0729 : innerTest entries0728 entries0729 entries0730 = true := by
  cega

/-- The test of the row `730` passes on the stored numbers of the rows `729`, `730`, `731`:
the guard and the second differences. -/
theorem test0730 : innerTest entries0729 entries0730 entries0731 = true := by
  cega

/-- The test of the row `731` passes on the stored numbers of the rows `730`, `731`, `732`:
the guard and the second differences. -/
theorem test0731 : innerTest entries0730 entries0731 entries0732 = true := by
  cega

/-- The test of the row `732` passes on the stored numbers of the rows `731`, `732`, `733`:
the guard and the second differences. -/
theorem test0732 : innerTest entries0731 entries0732 entries0733 = true := by
  cega

/-- The test of the row `733` passes on the stored numbers of the rows `732`, `733`, `734`:
the guard and the second differences. -/
theorem test0733 : innerTest entries0732 entries0733 entries0734 = true := by
  cega

/-- The test of the row `734` passes on the stored numbers of the rows `733`, `734`, `735`:
the guard and the second differences. -/
theorem test0734 : innerTest entries0733 entries0734 entries0735 = true := by
  cega

/-- The test of the row `735` passes on the stored numbers of the rows `734`, `735`, `736`:
the guard and the second differences. -/
theorem test0735 : innerTest entries0734 entries0735 entries0736 = true := by
  cega

/-- The test `rowTest j` passes for `728 ≤ j ≤ 735`. -/
theorem tests091_spec (j : ℕ) (ha : 728 ≤ j) (hb : j ≤ 735) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0727_eq
      entries0728_eq entries0729_eq test0728
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0728_eq
      entries0729_eq entries0730_eq test0729
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0729_eq
      entries0730_eq entries0731_eq test0730
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0730_eq
      entries0731_eq entries0732_eq test0731
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0731_eq
      entries0732_eq entries0733_eq test0732
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0732_eq
      entries0733_eq entries0734_eq test0733
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0733_eq
      entries0734_eq entries0735_eq test0734
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0734_eq
      entries0735_eq entries0736_eq test0735

end NavierStokes.Nonuniqueness.Exact.November.Strain
