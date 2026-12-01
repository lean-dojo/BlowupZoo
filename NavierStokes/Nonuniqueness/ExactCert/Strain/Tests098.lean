/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries097
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries098
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries099
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests090

/-!
# The rows 784 to 791 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `784` to `791` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0784` to `test0791` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests098_spec` (one example): `rowTest j` passes for the rows `784` to `791`.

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

/-- The test of the row `784` passes on the stored numbers of the rows `783`, `784`, `785`:
the guard and the second differences. -/
theorem test0784 : innerTest entries0783 entries0784 entries0785 = true := by
  cega

/-- The test of the row `785` passes on the stored numbers of the rows `784`, `785`, `786`:
the guard and the second differences. -/
theorem test0785 : innerTest entries0784 entries0785 entries0786 = true := by
  cega

/-- The test of the row `786` passes on the stored numbers of the rows `785`, `786`, `787`:
the guard and the second differences. -/
theorem test0786 : innerTest entries0785 entries0786 entries0787 = true := by
  cega

/-- The test of the row `787` passes on the stored numbers of the rows `786`, `787`, `788`:
the guard and the second differences. -/
theorem test0787 : innerTest entries0786 entries0787 entries0788 = true := by
  cega

/-- The test of the row `788` passes on the stored numbers of the rows `787`, `788`, `789`:
the guard and the second differences. -/
theorem test0788 : innerTest entries0787 entries0788 entries0789 = true := by
  cega

/-- The test of the row `789` passes on the stored numbers of the rows `788`, `789`, `790`:
the guard and the second differences. -/
theorem test0789 : innerTest entries0788 entries0789 entries0790 = true := by
  cega

/-- The test of the row `790` passes on the stored numbers of the rows `789`, `790`, `791`:
the guard and the second differences. -/
theorem test0790 : innerTest entries0789 entries0790 entries0791 = true := by
  cega

/-- The test of the row `791` passes on the stored numbers of the rows `790`, `791`, `792`:
the guard and the second differences. -/
theorem test0791 : innerTest entries0790 entries0791 entries0792 = true := by
  cega

/-- The test `rowTest j` passes for `784 ≤ j ≤ 791`. -/
theorem tests098_spec (j : ℕ) (ha : 784 ≤ j) (hb : j ≤ 791) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0783_eq
      entries0784_eq entries0785_eq test0784
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0784_eq
      entries0785_eq entries0786_eq test0785
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0785_eq
      entries0786_eq entries0787_eq test0786
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0786_eq
      entries0787_eq entries0788_eq test0787
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0787_eq
      entries0788_eq entries0789_eq test0788
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0788_eq
      entries0789_eq entries0790_eq test0789
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0789_eq
      entries0790_eq entries0791_eq test0790
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0790_eq
      entries0791_eq entries0792_eq test0791

end NavierStokes.Nonuniqueness.Exact.November.Strain
