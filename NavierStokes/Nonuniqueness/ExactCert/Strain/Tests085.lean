/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries084
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries085
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries086
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests077

/-!
# The rows 680 to 687 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `680` to `687` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0680` to `test0687` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests085_spec` (one example): `rowTest j` passes for the rows `680` to `687`.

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

/-- The test of the row `680` passes on the stored numbers of the rows `679`, `680`, `681`:
the guard and the second differences. -/
theorem test0680 : innerTest entries0679 entries0680 entries0681 = true := by
  cega

/-- The test of the row `681` passes on the stored numbers of the rows `680`, `681`, `682`:
the guard and the second differences. -/
theorem test0681 : innerTest entries0680 entries0681 entries0682 = true := by
  cega

/-- The test of the row `682` passes on the stored numbers of the rows `681`, `682`, `683`:
the guard and the second differences. -/
theorem test0682 : innerTest entries0681 entries0682 entries0683 = true := by
  cega

/-- The test of the row `683` passes on the stored numbers of the rows `682`, `683`, `684`:
the guard and the second differences. -/
theorem test0683 : innerTest entries0682 entries0683 entries0684 = true := by
  cega

/-- The test of the row `684` passes on the stored numbers of the rows `683`, `684`, `685`:
the guard and the second differences. -/
theorem test0684 : innerTest entries0683 entries0684 entries0685 = true := by
  cega

/-- The test of the row `685` passes on the stored numbers of the rows `684`, `685`, `686`:
the guard and the second differences. -/
theorem test0685 : innerTest entries0684 entries0685 entries0686 = true := by
  cega

/-- The test of the row `686` passes on the stored numbers of the rows `685`, `686`, `687`:
the guard and the second differences. -/
theorem test0686 : innerTest entries0685 entries0686 entries0687 = true := by
  cega

/-- The test of the row `687` passes on the stored numbers of the rows `686`, `687`, `688`:
the guard and the second differences. -/
theorem test0687 : innerTest entries0686 entries0687 entries0688 = true := by
  cega

/-- The test `rowTest j` passes for `680 ≤ j ≤ 687`. -/
theorem tests085_spec (j : ℕ) (ha : 680 ≤ j) (hb : j ≤ 687) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0679_eq
      entries0680_eq entries0681_eq test0680
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0680_eq
      entries0681_eq entries0682_eq test0681
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0681_eq
      entries0682_eq entries0683_eq test0682
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0682_eq
      entries0683_eq entries0684_eq test0683
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0683_eq
      entries0684_eq entries0685_eq test0684
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0684_eq
      entries0685_eq entries0686_eq test0685
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0685_eq
      entries0686_eq entries0687_eq test0686
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0686_eq
      entries0687_eq entries0688_eq test0687

end NavierStokes.Nonuniqueness.Exact.November.Strain
