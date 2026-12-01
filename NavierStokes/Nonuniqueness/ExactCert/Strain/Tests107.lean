/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries106
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries107
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries108
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests099

/-!
# The rows 856 to 863 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `856` to `863` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0856` to `test0863` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests107_spec` (one example): `rowTest j` passes for the rows `856` to `863`.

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

/-- The test of the row `856` passes on the stored numbers of the rows `855`, `856`, `857`:
the guard and the second differences. -/
theorem test0856 : innerTest entries0855 entries0856 entries0857 = true := by
  cega

/-- The test of the row `857` passes on the stored numbers of the rows `856`, `857`, `858`:
the guard and the second differences. -/
theorem test0857 : innerTest entries0856 entries0857 entries0858 = true := by
  cega

/-- The test of the row `858` passes on the stored numbers of the rows `857`, `858`, `859`:
the guard and the second differences. -/
theorem test0858 : innerTest entries0857 entries0858 entries0859 = true := by
  cega

/-- The test of the row `859` passes on the stored numbers of the rows `858`, `859`, `860`:
the guard and the second differences. -/
theorem test0859 : innerTest entries0858 entries0859 entries0860 = true := by
  cega

/-- The test of the row `860` passes on the stored numbers of the rows `859`, `860`, `861`:
the guard and the second differences. -/
theorem test0860 : innerTest entries0859 entries0860 entries0861 = true := by
  cega

/-- The test of the row `861` passes on the stored numbers of the rows `860`, `861`, `862`:
the guard and the second differences. -/
theorem test0861 : innerTest entries0860 entries0861 entries0862 = true := by
  cega

/-- The test of the row `862` passes on the stored numbers of the rows `861`, `862`, `863`:
the guard and the second differences. -/
theorem test0862 : innerTest entries0861 entries0862 entries0863 = true := by
  cega

/-- The test of the row `863` passes on the stored numbers of the rows `862`, `863`, `864`:
the guard and the second differences. -/
theorem test0863 : innerTest entries0862 entries0863 entries0864 = true := by
  cega

/-- The test `rowTest j` passes for `856 ≤ j ≤ 863`. -/
theorem tests107_spec (j : ℕ) (ha : 856 ≤ j) (hb : j ≤ 863) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0855_eq
      entries0856_eq entries0857_eq test0856
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0856_eq
      entries0857_eq entries0858_eq test0857
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0857_eq
      entries0858_eq entries0859_eq test0858
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0858_eq
      entries0859_eq entries0860_eq test0859
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0859_eq
      entries0860_eq entries0861_eq test0860
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0860_eq
      entries0861_eq entries0862_eq test0861
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0861_eq
      entries0862_eq entries0863_eq test0862
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0862_eq
      entries0863_eq entries0864_eq test0863

end NavierStokes.Nonuniqueness.Exact.November.Strain
