/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries105
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries106
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries107
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests098

/-!
# The rows 848 to 855 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `848` to `855` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0848` to `test0855` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests106_spec` (one example): `rowTest j` passes for the rows `848` to `855`.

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

/-- The test of the row `848` passes on the stored numbers of the rows `847`, `848`, `849`:
the guard and the second differences. -/
theorem test0848 : innerTest entries0847 entries0848 entries0849 = true := by
  cega

/-- The test of the row `849` passes on the stored numbers of the rows `848`, `849`, `850`:
the guard and the second differences. -/
theorem test0849 : innerTest entries0848 entries0849 entries0850 = true := by
  cega

/-- The test of the row `850` passes on the stored numbers of the rows `849`, `850`, `851`:
the guard and the second differences. -/
theorem test0850 : innerTest entries0849 entries0850 entries0851 = true := by
  cega

/-- The test of the row `851` passes on the stored numbers of the rows `850`, `851`, `852`:
the guard and the second differences. -/
theorem test0851 : innerTest entries0850 entries0851 entries0852 = true := by
  cega

/-- The test of the row `852` passes on the stored numbers of the rows `851`, `852`, `853`:
the guard and the second differences. -/
theorem test0852 : innerTest entries0851 entries0852 entries0853 = true := by
  cega

/-- The test of the row `853` passes on the stored numbers of the rows `852`, `853`, `854`:
the guard and the second differences. -/
theorem test0853 : innerTest entries0852 entries0853 entries0854 = true := by
  cega

/-- The test of the row `854` passes on the stored numbers of the rows `853`, `854`, `855`:
the guard and the second differences. -/
theorem test0854 : innerTest entries0853 entries0854 entries0855 = true := by
  cega

/-- The test of the row `855` passes on the stored numbers of the rows `854`, `855`, `856`:
the guard and the second differences. -/
theorem test0855 : innerTest entries0854 entries0855 entries0856 = true := by
  cega

/-- The test `rowTest j` passes for `848 ≤ j ≤ 855`. -/
theorem tests106_spec (j : ℕ) (ha : 848 ≤ j) (hb : j ≤ 855) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0847_eq
      entries0848_eq entries0849_eq test0848
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0848_eq
      entries0849_eq entries0850_eq test0849
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0849_eq
      entries0850_eq entries0851_eq test0850
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0850_eq
      entries0851_eq entries0852_eq test0851
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0851_eq
      entries0852_eq entries0853_eq test0852
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0852_eq
      entries0853_eq entries0854_eq test0853
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0853_eq
      entries0854_eq entries0855_eq test0854
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0854_eq
      entries0855_eq entries0856_eq test0855

end NavierStokes.Nonuniqueness.Exact.November.Strain
