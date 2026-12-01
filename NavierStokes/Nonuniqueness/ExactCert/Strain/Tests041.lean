/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries040
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries041
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries042
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests033

/-!
# The rows 328 to 335 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `328` to `335` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0328` to `test0335` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests041_spec` (one example): `rowTest j` passes for the rows `328` to `335`.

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

/-- The test of the row `328` passes on the stored numbers of the rows `327`, `328`, `329`:
the guard and the second differences. -/
theorem test0328 : innerTest entries0327 entries0328 entries0329 = true := by
  cega

/-- The test of the row `329` passes on the stored numbers of the rows `328`, `329`, `330`:
the guard and the second differences. -/
theorem test0329 : innerTest entries0328 entries0329 entries0330 = true := by
  cega

/-- The test of the row `330` passes on the stored numbers of the rows `329`, `330`, `331`:
the guard and the second differences. -/
theorem test0330 : innerTest entries0329 entries0330 entries0331 = true := by
  cega

/-- The test of the row `331` passes on the stored numbers of the rows `330`, `331`, `332`:
the guard and the second differences. -/
theorem test0331 : innerTest entries0330 entries0331 entries0332 = true := by
  cega

/-- The test of the row `332` passes on the stored numbers of the rows `331`, `332`, `333`:
the guard and the second differences. -/
theorem test0332 : innerTest entries0331 entries0332 entries0333 = true := by
  cega

/-- The test of the row `333` passes on the stored numbers of the rows `332`, `333`, `334`:
the guard and the second differences. -/
theorem test0333 : innerTest entries0332 entries0333 entries0334 = true := by
  cega

/-- The test of the row `334` passes on the stored numbers of the rows `333`, `334`, `335`:
the guard and the second differences. -/
theorem test0334 : innerTest entries0333 entries0334 entries0335 = true := by
  cega

/-- The test of the row `335` passes on the stored numbers of the rows `334`, `335`, `336`:
the guard and the second differences. -/
theorem test0335 : innerTest entries0334 entries0335 entries0336 = true := by
  cega

/-- The test `rowTest j` passes for `328 ≤ j ≤ 335`. -/
theorem tests041_spec (j : ℕ) (ha : 328 ≤ j) (hb : j ≤ 335) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0327_eq
      entries0328_eq entries0329_eq test0328
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0328_eq
      entries0329_eq entries0330_eq test0329
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0329_eq
      entries0330_eq entries0331_eq test0330
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0330_eq
      entries0331_eq entries0332_eq test0331
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0331_eq
      entries0332_eq entries0333_eq test0332
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0332_eq
      entries0333_eq entries0334_eq test0333
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0333_eq
      entries0334_eq entries0335_eq test0334
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0334_eq
      entries0335_eq entries0336_eq test0335

end NavierStokes.Nonuniqueness.Exact.November.Strain
