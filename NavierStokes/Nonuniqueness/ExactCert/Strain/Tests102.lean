/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries101
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries102
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries103
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests094

/-!
# The rows 816 to 823 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `816` to `823` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0816` to `test0823` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests102_spec` (one example): `rowTest j` passes for the rows `816` to `823`.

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

/-- The test of the row `816` passes on the stored numbers of the rows `815`, `816`, `817`:
the guard and the second differences. -/
theorem test0816 : innerTest entries0815 entries0816 entries0817 = true := by
  cega

/-- The test of the row `817` passes on the stored numbers of the rows `816`, `817`, `818`:
the guard and the second differences. -/
theorem test0817 : innerTest entries0816 entries0817 entries0818 = true := by
  cega

/-- The test of the row `818` passes on the stored numbers of the rows `817`, `818`, `819`:
the guard and the second differences. -/
theorem test0818 : innerTest entries0817 entries0818 entries0819 = true := by
  cega

/-- The test of the row `819` passes on the stored numbers of the rows `818`, `819`, `820`:
the guard and the second differences. -/
theorem test0819 : innerTest entries0818 entries0819 entries0820 = true := by
  cega

/-- The test of the row `820` passes on the stored numbers of the rows `819`, `820`, `821`:
the guard and the second differences. -/
theorem test0820 : innerTest entries0819 entries0820 entries0821 = true := by
  cega

/-- The test of the row `821` passes on the stored numbers of the rows `820`, `821`, `822`:
the guard and the second differences. -/
theorem test0821 : innerTest entries0820 entries0821 entries0822 = true := by
  cega

/-- The test of the row `822` passes on the stored numbers of the rows `821`, `822`, `823`:
the guard and the second differences. -/
theorem test0822 : innerTest entries0821 entries0822 entries0823 = true := by
  cega

/-- The test of the row `823` passes on the stored numbers of the rows `822`, `823`, `824`:
the guard and the second differences. -/
theorem test0823 : innerTest entries0822 entries0823 entries0824 = true := by
  cega

/-- The test `rowTest j` passes for `816 ≤ j ≤ 823`. -/
theorem tests102_spec (j : ℕ) (ha : 816 ≤ j) (hb : j ≤ 823) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0815_eq
      entries0816_eq entries0817_eq test0816
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0816_eq
      entries0817_eq entries0818_eq test0817
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0817_eq
      entries0818_eq entries0819_eq test0818
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0818_eq
      entries0819_eq entries0820_eq test0819
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0819_eq
      entries0820_eq entries0821_eq test0820
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0820_eq
      entries0821_eq entries0822_eq test0821
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0821_eq
      entries0822_eq entries0823_eq test0822
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0822_eq
      entries0823_eq entries0824_eq test0823

end NavierStokes.Nonuniqueness.Exact.November.Strain
