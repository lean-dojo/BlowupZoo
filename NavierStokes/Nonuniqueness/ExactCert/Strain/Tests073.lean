/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries072
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries073
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries074
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests065

/-!
# The rows 584 to 591 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `584` to `591` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0584` to `test0591` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests073_spec` (one example): `rowTest j` passes for the rows `584` to `591`.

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

/-- The test of the row `584` passes on the stored numbers of the rows `583`, `584`, `585`:
the guard and the second differences. -/
theorem test0584 : innerTest entries0583 entries0584 entries0585 = true := by
  cega

/-- The test of the row `585` passes on the stored numbers of the rows `584`, `585`, `586`:
the guard and the second differences. -/
theorem test0585 : innerTest entries0584 entries0585 entries0586 = true := by
  cega

/-- The test of the row `586` passes on the stored numbers of the rows `585`, `586`, `587`:
the guard and the second differences. -/
theorem test0586 : innerTest entries0585 entries0586 entries0587 = true := by
  cega

/-- The test of the row `587` passes on the stored numbers of the rows `586`, `587`, `588`:
the guard and the second differences. -/
theorem test0587 : innerTest entries0586 entries0587 entries0588 = true := by
  cega

/-- The test of the row `588` passes on the stored numbers of the rows `587`, `588`, `589`:
the guard and the second differences. -/
theorem test0588 : innerTest entries0587 entries0588 entries0589 = true := by
  cega

/-- The test of the row `589` passes on the stored numbers of the rows `588`, `589`, `590`:
the guard and the second differences. -/
theorem test0589 : innerTest entries0588 entries0589 entries0590 = true := by
  cega

/-- The test of the row `590` passes on the stored numbers of the rows `589`, `590`, `591`:
the guard and the second differences. -/
theorem test0590 : innerTest entries0589 entries0590 entries0591 = true := by
  cega

/-- The test of the row `591` passes on the stored numbers of the rows `590`, `591`, `592`:
the guard and the second differences. -/
theorem test0591 : innerTest entries0590 entries0591 entries0592 = true := by
  cega

/-- The test `rowTest j` passes for `584 ≤ j ≤ 591`. -/
theorem tests073_spec (j : ℕ) (ha : 584 ≤ j) (hb : j ≤ 591) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0583_eq
      entries0584_eq entries0585_eq test0584
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0584_eq
      entries0585_eq entries0586_eq test0585
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0585_eq
      entries0586_eq entries0587_eq test0586
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0586_eq
      entries0587_eq entries0588_eq test0587
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0587_eq
      entries0588_eq entries0589_eq test0588
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0588_eq
      entries0589_eq entries0590_eq test0589
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0589_eq
      entries0590_eq entries0591_eq test0590
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0590_eq
      entries0591_eq entries0592_eq test0591

end NavierStokes.Nonuniqueness.Exact.November.Strain
