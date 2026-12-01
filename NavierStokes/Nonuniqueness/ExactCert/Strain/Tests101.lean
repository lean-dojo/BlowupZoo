/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries100
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries101
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries102
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests093

/-!
# The rows 808 to 815 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `808` to `815` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0808` to `test0815` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests101_spec` (one example): `rowTest j` passes for the rows `808` to `815`.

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

/-- The test of the row `808` passes on the stored numbers of the rows `807`, `808`, `809`:
the guard and the second differences. -/
theorem test0808 : innerTest entries0807 entries0808 entries0809 = true := by
  cega

/-- The test of the row `809` passes on the stored numbers of the rows `808`, `809`, `810`:
the guard and the second differences. -/
theorem test0809 : innerTest entries0808 entries0809 entries0810 = true := by
  cega

/-- The test of the row `810` passes on the stored numbers of the rows `809`, `810`, `811`:
the guard and the second differences. -/
theorem test0810 : innerTest entries0809 entries0810 entries0811 = true := by
  cega

/-- The test of the row `811` passes on the stored numbers of the rows `810`, `811`, `812`:
the guard and the second differences. -/
theorem test0811 : innerTest entries0810 entries0811 entries0812 = true := by
  cega

/-- The test of the row `812` passes on the stored numbers of the rows `811`, `812`, `813`:
the guard and the second differences. -/
theorem test0812 : innerTest entries0811 entries0812 entries0813 = true := by
  cega

/-- The test of the row `813` passes on the stored numbers of the rows `812`, `813`, `814`:
the guard and the second differences. -/
theorem test0813 : innerTest entries0812 entries0813 entries0814 = true := by
  cega

/-- The test of the row `814` passes on the stored numbers of the rows `813`, `814`, `815`:
the guard and the second differences. -/
theorem test0814 : innerTest entries0813 entries0814 entries0815 = true := by
  cega

/-- The test of the row `815` passes on the stored numbers of the rows `814`, `815`, `816`:
the guard and the second differences. -/
theorem test0815 : innerTest entries0814 entries0815 entries0816 = true := by
  cega

/-- The test `rowTest j` passes for `808 ≤ j ≤ 815`. -/
theorem tests101_spec (j : ℕ) (ha : 808 ≤ j) (hb : j ≤ 815) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0807_eq
      entries0808_eq entries0809_eq test0808
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0808_eq
      entries0809_eq entries0810_eq test0809
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0809_eq
      entries0810_eq entries0811_eq test0810
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0810_eq
      entries0811_eq entries0812_eq test0811
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0811_eq
      entries0812_eq entries0813_eq test0812
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0812_eq
      entries0813_eq entries0814_eq test0813
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0813_eq
      entries0814_eq entries0815_eq test0814
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0814_eq
      entries0815_eq entries0816_eq test0815

end NavierStokes.Nonuniqueness.Exact.November.Strain
