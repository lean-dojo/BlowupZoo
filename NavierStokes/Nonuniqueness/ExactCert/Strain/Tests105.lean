/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries104
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries105
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries106
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests097

/-!
# The rows 840 to 847 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `840` to `847` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0840` to `test0847` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests105_spec` (one example): `rowTest j` passes for the rows `840` to `847`.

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

/-- The test of the row `840` passes on the stored numbers of the rows `839`, `840`, `841`:
the guard and the second differences. -/
theorem test0840 : innerTest entries0839 entries0840 entries0841 = true := by
  cega

/-- The test of the row `841` passes on the stored numbers of the rows `840`, `841`, `842`:
the guard and the second differences. -/
theorem test0841 : innerTest entries0840 entries0841 entries0842 = true := by
  cega

/-- The test of the row `842` passes on the stored numbers of the rows `841`, `842`, `843`:
the guard and the second differences. -/
theorem test0842 : innerTest entries0841 entries0842 entries0843 = true := by
  cega

/-- The test of the row `843` passes on the stored numbers of the rows `842`, `843`, `844`:
the guard and the second differences. -/
theorem test0843 : innerTest entries0842 entries0843 entries0844 = true := by
  cega

/-- The test of the row `844` passes on the stored numbers of the rows `843`, `844`, `845`:
the guard and the second differences. -/
theorem test0844 : innerTest entries0843 entries0844 entries0845 = true := by
  cega

/-- The test of the row `845` passes on the stored numbers of the rows `844`, `845`, `846`:
the guard and the second differences. -/
theorem test0845 : innerTest entries0844 entries0845 entries0846 = true := by
  cega

/-- The test of the row `846` passes on the stored numbers of the rows `845`, `846`, `847`:
the guard and the second differences. -/
theorem test0846 : innerTest entries0845 entries0846 entries0847 = true := by
  cega

/-- The test of the row `847` passes on the stored numbers of the rows `846`, `847`, `848`:
the guard and the second differences. -/
theorem test0847 : innerTest entries0846 entries0847 entries0848 = true := by
  cega

/-- The test `rowTest j` passes for `840 ≤ j ≤ 847`. -/
theorem tests105_spec (j : ℕ) (ha : 840 ≤ j) (hb : j ≤ 847) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0839_eq
      entries0840_eq entries0841_eq test0840
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0840_eq
      entries0841_eq entries0842_eq test0841
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0841_eq
      entries0842_eq entries0843_eq test0842
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0842_eq
      entries0843_eq entries0844_eq test0843
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0843_eq
      entries0844_eq entries0845_eq test0844
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0844_eq
      entries0845_eq entries0846_eq test0845
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0845_eq
      entries0846_eq entries0847_eq test0846
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0846_eq
      entries0847_eq entries0848_eq test0847

end NavierStokes.Nonuniqueness.Exact.November.Strain
