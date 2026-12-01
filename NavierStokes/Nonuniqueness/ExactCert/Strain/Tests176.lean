/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries175
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries176
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests168

/-!
# The rows 1408 to 1410 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1408` to `1410` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 3 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1408` to `test1410` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests176_spec` (one example): `rowTest j` passes for the rows `1408` to `1410`.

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

/-- The test of the row `1408` passes on the stored numbers of the rows `1407`, `1408`, `1409`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1408 : outerTest entries1407 entries1408 entries1409 = true := by
  cega

/-- The test of the row `1409` passes on the stored numbers of the rows `1408`, `1409`, `1410`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1409 : outerTest entries1408 entries1409 entries1410 = true := by
  cega

/-- The test of the row `1410` passes on the stored numbers of the rows `1410` and `1409`
(the row `1409` is the neighbour on both sides, by reflection):
the guard, the second differences and Sylvester's criterion. -/
theorem test1410 : outerTest entries1409 entries1410 entries1409 = true := by
  cega

/-- The test `rowTest j` passes for `1408 ≤ j ≤ 1410`. -/
theorem tests176_spec (j : ℕ) (ha : 1408 ≤ j) (hb : j ≤ 1410) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1407_eq
      entries1408_eq entries1409_eq test1408
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1408_eq
      entries1409_eq entries1410_eq test1409
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1409_eq
      entries1410_eq entries1409_eq test1410

end NavierStokes.Nonuniqueness.Exact.November.Strain
