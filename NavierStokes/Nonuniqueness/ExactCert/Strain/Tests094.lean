/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries093
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries094
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries095
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests086

/-!
# The rows 752 to 759 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `752` to `759` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0752` to `test0759` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests094_spec` (one example): `rowTest j` passes for the rows `752` to `759`.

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

/-- The test of the row `752` passes on the stored numbers of the rows `751`, `752`, `753`:
the guard and the second differences. -/
theorem test0752 : innerTest entries0751 entries0752 entries0753 = true := by
  cega

/-- The test of the row `753` passes on the stored numbers of the rows `752`, `753`, `754`:
the guard and the second differences. -/
theorem test0753 : innerTest entries0752 entries0753 entries0754 = true := by
  cega

/-- The test of the row `754` passes on the stored numbers of the rows `753`, `754`, `755`:
the guard and the second differences. -/
theorem test0754 : innerTest entries0753 entries0754 entries0755 = true := by
  cega

/-- The test of the row `755` passes on the stored numbers of the rows `754`, `755`, `756`:
the guard and the second differences. -/
theorem test0755 : innerTest entries0754 entries0755 entries0756 = true := by
  cega

/-- The test of the row `756` passes on the stored numbers of the rows `755`, `756`, `757`:
the guard and the second differences. -/
theorem test0756 : innerTest entries0755 entries0756 entries0757 = true := by
  cega

/-- The test of the row `757` passes on the stored numbers of the rows `756`, `757`, `758`:
the guard and the second differences. -/
theorem test0757 : innerTest entries0756 entries0757 entries0758 = true := by
  cega

/-- The test of the row `758` passes on the stored numbers of the rows `757`, `758`, `759`:
the guard and the second differences. -/
theorem test0758 : innerTest entries0757 entries0758 entries0759 = true := by
  cega

/-- The test of the row `759` passes on the stored numbers of the rows `758`, `759`, `760`:
the guard and the second differences. -/
theorem test0759 : innerTest entries0758 entries0759 entries0760 = true := by
  cega

/-- The test `rowTest j` passes for `752 ≤ j ≤ 759`. -/
theorem tests094_spec (j : ℕ) (ha : 752 ≤ j) (hb : j ≤ 759) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0751_eq
      entries0752_eq entries0753_eq test0752
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0752_eq
      entries0753_eq entries0754_eq test0753
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0753_eq
      entries0754_eq entries0755_eq test0754
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0754_eq
      entries0755_eq entries0756_eq test0755
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0755_eq
      entries0756_eq entries0757_eq test0756
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0756_eq
      entries0757_eq entries0758_eq test0757
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0757_eq
      entries0758_eq entries0759_eq test0758
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0758_eq
      entries0759_eq entries0760_eq test0759

end NavierStokes.Nonuniqueness.Exact.November.Strain
