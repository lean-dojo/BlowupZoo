/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries071
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries072
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries073
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests064

/-!
# The rows 576 to 583 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `576` to `583` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0576` to `test0583` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests072_spec` (one example): `rowTest j` passes for the rows `576` to `583`.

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

/-- The test of the row `576` passes on the stored numbers of the rows `575`, `576`, `577`:
the guard and the second differences. -/
theorem test0576 : innerTest entries0575 entries0576 entries0577 = true := by
  cega

/-- The test of the row `577` passes on the stored numbers of the rows `576`, `577`, `578`:
the guard and the second differences. -/
theorem test0577 : innerTest entries0576 entries0577 entries0578 = true := by
  cega

/-- The test of the row `578` passes on the stored numbers of the rows `577`, `578`, `579`:
the guard and the second differences. -/
theorem test0578 : innerTest entries0577 entries0578 entries0579 = true := by
  cega

/-- The test of the row `579` passes on the stored numbers of the rows `578`, `579`, `580`:
the guard and the second differences. -/
theorem test0579 : innerTest entries0578 entries0579 entries0580 = true := by
  cega

/-- The test of the row `580` passes on the stored numbers of the rows `579`, `580`, `581`:
the guard and the second differences. -/
theorem test0580 : innerTest entries0579 entries0580 entries0581 = true := by
  cega

/-- The test of the row `581` passes on the stored numbers of the rows `580`, `581`, `582`:
the guard and the second differences. -/
theorem test0581 : innerTest entries0580 entries0581 entries0582 = true := by
  cega

/-- The test of the row `582` passes on the stored numbers of the rows `581`, `582`, `583`:
the guard and the second differences. -/
theorem test0582 : innerTest entries0581 entries0582 entries0583 = true := by
  cega

/-- The test of the row `583` passes on the stored numbers of the rows `582`, `583`, `584`:
the guard and the second differences. -/
theorem test0583 : innerTest entries0582 entries0583 entries0584 = true := by
  cega

/-- The test `rowTest j` passes for `576 ≤ j ≤ 583`. -/
theorem tests072_spec (j : ℕ) (ha : 576 ≤ j) (hb : j ≤ 583) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0575_eq
      entries0576_eq entries0577_eq test0576
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0576_eq
      entries0577_eq entries0578_eq test0577
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0577_eq
      entries0578_eq entries0579_eq test0578
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0578_eq
      entries0579_eq entries0580_eq test0579
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0579_eq
      entries0580_eq entries0581_eq test0580
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0580_eq
      entries0581_eq entries0582_eq test0581
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0581_eq
      entries0582_eq entries0583_eq test0582
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0582_eq
      entries0583_eq entries0584_eq test0583

end NavierStokes.Nonuniqueness.Exact.November.Strain
