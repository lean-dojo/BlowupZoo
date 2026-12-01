/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries077
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries078
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries079
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests070

/-!
# The rows 624 to 631 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `624` to `631` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0624` to `test0631` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests078_spec` (one example): `rowTest j` passes for the rows `624` to `631`.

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

/-- The test of the row `624` passes on the stored numbers of the rows `623`, `624`, `625`:
the guard and the second differences. -/
theorem test0624 : innerTest entries0623 entries0624 entries0625 = true := by
  cega

/-- The test of the row `625` passes on the stored numbers of the rows `624`, `625`, `626`:
the guard and the second differences. -/
theorem test0625 : innerTest entries0624 entries0625 entries0626 = true := by
  cega

/-- The test of the row `626` passes on the stored numbers of the rows `625`, `626`, `627`:
the guard and the second differences. -/
theorem test0626 : innerTest entries0625 entries0626 entries0627 = true := by
  cega

/-- The test of the row `627` passes on the stored numbers of the rows `626`, `627`, `628`:
the guard and the second differences. -/
theorem test0627 : innerTest entries0626 entries0627 entries0628 = true := by
  cega

/-- The test of the row `628` passes on the stored numbers of the rows `627`, `628`, `629`:
the guard and the second differences. -/
theorem test0628 : innerTest entries0627 entries0628 entries0629 = true := by
  cega

/-- The test of the row `629` passes on the stored numbers of the rows `628`, `629`, `630`:
the guard and the second differences. -/
theorem test0629 : innerTest entries0628 entries0629 entries0630 = true := by
  cega

/-- The test of the row `630` passes on the stored numbers of the rows `629`, `630`, `631`:
the guard and the second differences. -/
theorem test0630 : innerTest entries0629 entries0630 entries0631 = true := by
  cega

/-- The test of the row `631` passes on the stored numbers of the rows `630`, `631`, `632`:
the guard and the second differences. -/
theorem test0631 : innerTest entries0630 entries0631 entries0632 = true := by
  cega

/-- The test `rowTest j` passes for `624 ≤ j ≤ 631`. -/
theorem tests078_spec (j : ℕ) (ha : 624 ≤ j) (hb : j ≤ 631) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0623_eq
      entries0624_eq entries0625_eq test0624
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0624_eq
      entries0625_eq entries0626_eq test0625
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0625_eq
      entries0626_eq entries0627_eq test0626
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0626_eq
      entries0627_eq entries0628_eq test0627
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0627_eq
      entries0628_eq entries0629_eq test0628
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0628_eq
      entries0629_eq entries0630_eq test0629
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0629_eq
      entries0630_eq entries0631_eq test0630
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0630_eq
      entries0631_eq entries0632_eq test0631

end NavierStokes.Nonuniqueness.Exact.November.Strain
