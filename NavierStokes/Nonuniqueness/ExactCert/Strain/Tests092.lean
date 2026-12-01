/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries091
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries092
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries093
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests084

/-!
# The rows 736 to 743 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `736` to `743` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0736` to `test0743` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests092_spec` (one example): `rowTest j` passes for the rows `736` to `743`.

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

/-- The test of the row `736` passes on the stored numbers of the rows `735`, `736`, `737`:
the guard and the second differences. -/
theorem test0736 : innerTest entries0735 entries0736 entries0737 = true := by
  cega

/-- The test of the row `737` passes on the stored numbers of the rows `736`, `737`, `738`:
the guard and the second differences. -/
theorem test0737 : innerTest entries0736 entries0737 entries0738 = true := by
  cega

/-- The test of the row `738` passes on the stored numbers of the rows `737`, `738`, `739`:
the guard and the second differences. -/
theorem test0738 : innerTest entries0737 entries0738 entries0739 = true := by
  cega

/-- The test of the row `739` passes on the stored numbers of the rows `738`, `739`, `740`:
the guard and the second differences. -/
theorem test0739 : innerTest entries0738 entries0739 entries0740 = true := by
  cega

/-- The test of the row `740` passes on the stored numbers of the rows `739`, `740`, `741`:
the guard and the second differences. -/
theorem test0740 : innerTest entries0739 entries0740 entries0741 = true := by
  cega

/-- The test of the row `741` passes on the stored numbers of the rows `740`, `741`, `742`:
the guard and the second differences. -/
theorem test0741 : innerTest entries0740 entries0741 entries0742 = true := by
  cega

/-- The test of the row `742` passes on the stored numbers of the rows `741`, `742`, `743`:
the guard and the second differences. -/
theorem test0742 : innerTest entries0741 entries0742 entries0743 = true := by
  cega

/-- The test of the row `743` passes on the stored numbers of the rows `742`, `743`, `744`:
the guard and the second differences. -/
theorem test0743 : innerTest entries0742 entries0743 entries0744 = true := by
  cega

/-- The test `rowTest j` passes for `736 ≤ j ≤ 743`. -/
theorem tests092_spec (j : ℕ) (ha : 736 ≤ j) (hb : j ≤ 743) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0735_eq
      entries0736_eq entries0737_eq test0736
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0736_eq
      entries0737_eq entries0738_eq test0737
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0737_eq
      entries0738_eq entries0739_eq test0738
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0738_eq
      entries0739_eq entries0740_eq test0739
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0739_eq
      entries0740_eq entries0741_eq test0740
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0740_eq
      entries0741_eq entries0742_eq test0741
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0741_eq
      entries0742_eq entries0743_eq test0742
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0742_eq
      entries0743_eq entries0744_eq test0743

end NavierStokes.Nonuniqueness.Exact.November.Strain
