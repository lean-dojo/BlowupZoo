/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries046
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries047
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries048
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests039

/-!
# The rows 376 to 383 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `376` to `383` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0376` to `test0383` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests047_spec` (one example): `rowTest j` passes for the rows `376` to `383`.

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

/-- The test of the row `376` passes on the stored numbers of the rows `375`, `376`, `377`:
the guard and the second differences. -/
theorem test0376 : innerTest entries0375 entries0376 entries0377 = true := by
  cega

/-- The test of the row `377` passes on the stored numbers of the rows `376`, `377`, `378`:
the guard and the second differences. -/
theorem test0377 : innerTest entries0376 entries0377 entries0378 = true := by
  cega

/-- The test of the row `378` passes on the stored numbers of the rows `377`, `378`, `379`:
the guard and the second differences. -/
theorem test0378 : innerTest entries0377 entries0378 entries0379 = true := by
  cega

/-- The test of the row `379` passes on the stored numbers of the rows `378`, `379`, `380`:
the guard and the second differences. -/
theorem test0379 : innerTest entries0378 entries0379 entries0380 = true := by
  cega

/-- The test of the row `380` passes on the stored numbers of the rows `379`, `380`, `381`:
the guard and the second differences. -/
theorem test0380 : innerTest entries0379 entries0380 entries0381 = true := by
  cega

/-- The test of the row `381` passes on the stored numbers of the rows `380`, `381`, `382`:
the guard and the second differences. -/
theorem test0381 : innerTest entries0380 entries0381 entries0382 = true := by
  cega

/-- The test of the row `382` passes on the stored numbers of the rows `381`, `382`, `383`:
the guard and the second differences. -/
theorem test0382 : innerTest entries0381 entries0382 entries0383 = true := by
  cega

/-- The test of the row `383` passes on the stored numbers of the rows `382`, `383`, `384`:
the guard and the second differences. -/
theorem test0383 : innerTest entries0382 entries0383 entries0384 = true := by
  cega

/-- The test `rowTest j` passes for `376 ≤ j ≤ 383`. -/
theorem tests047_spec (j : ℕ) (ha : 376 ≤ j) (hb : j ≤ 383) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0375_eq
      entries0376_eq entries0377_eq test0376
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0376_eq
      entries0377_eq entries0378_eq test0377
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0377_eq
      entries0378_eq entries0379_eq test0378
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0378_eq
      entries0379_eq entries0380_eq test0379
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0379_eq
      entries0380_eq entries0381_eq test0380
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0380_eq
      entries0381_eq entries0382_eq test0381
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0381_eq
      entries0382_eq entries0383_eq test0382
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0382_eq
      entries0383_eq entries0384_eq test0383

end NavierStokes.Nonuniqueness.Exact.November.Strain
