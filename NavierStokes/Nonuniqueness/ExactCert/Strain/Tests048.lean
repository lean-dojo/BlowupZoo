/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries047
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries048
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries049
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests040

/-!
# The rows 384 to 391 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `384` to `391` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0384` to `test0391` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests048_spec` (one example): `rowTest j` passes for the rows `384` to `391`.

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

/-- The test of the row `384` passes on the stored numbers of the rows `383`, `384`, `385`:
the guard and the second differences. -/
theorem test0384 : innerTest entries0383 entries0384 entries0385 = true := by
  cega

/-- The test of the row `385` passes on the stored numbers of the rows `384`, `385`, `386`:
the guard and the second differences. -/
theorem test0385 : innerTest entries0384 entries0385 entries0386 = true := by
  cega

/-- The test of the row `386` passes on the stored numbers of the rows `385`, `386`, `387`:
the guard and the second differences. -/
theorem test0386 : innerTest entries0385 entries0386 entries0387 = true := by
  cega

/-- The test of the row `387` passes on the stored numbers of the rows `386`, `387`, `388`:
the guard and the second differences. -/
theorem test0387 : innerTest entries0386 entries0387 entries0388 = true := by
  cega

/-- The test of the row `388` passes on the stored numbers of the rows `387`, `388`, `389`:
the guard and the second differences. -/
theorem test0388 : innerTest entries0387 entries0388 entries0389 = true := by
  cega

/-- The test of the row `389` passes on the stored numbers of the rows `388`, `389`, `390`:
the guard and the second differences. -/
theorem test0389 : innerTest entries0388 entries0389 entries0390 = true := by
  cega

/-- The test of the row `390` passes on the stored numbers of the rows `389`, `390`, `391`:
the guard and the second differences. -/
theorem test0390 : innerTest entries0389 entries0390 entries0391 = true := by
  cega

/-- The test of the row `391` passes on the stored numbers of the rows `390`, `391`, `392`:
the guard and the second differences. -/
theorem test0391 : innerTest entries0390 entries0391 entries0392 = true := by
  cega

/-- The test `rowTest j` passes for `384 ≤ j ≤ 391`. -/
theorem tests048_spec (j : ℕ) (ha : 384 ≤ j) (hb : j ≤ 391) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0383_eq
      entries0384_eq entries0385_eq test0384
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0384_eq
      entries0385_eq entries0386_eq test0385
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0385_eq
      entries0386_eq entries0387_eq test0386
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0386_eq
      entries0387_eq entries0388_eq test0387
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0387_eq
      entries0388_eq entries0389_eq test0388
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0388_eq
      entries0389_eq entries0390_eq test0389
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0389_eq
      entries0390_eq entries0391_eq test0390
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0390_eq
      entries0391_eq entries0392_eq test0391

end NavierStokes.Nonuniqueness.Exact.November.Strain
