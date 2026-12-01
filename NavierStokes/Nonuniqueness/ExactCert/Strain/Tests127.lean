/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries126
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries127
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries128
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests119

/-!
# The rows 1016 to 1023 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1016` to `1023` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1016` to `test1023` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests127_spec` (one example): `rowTest j` passes for the rows `1016` to `1023`.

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

/-- The test of the row `1016` passes on the stored numbers of the rows `1015`, `1016`, `1017`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1016 : outerTest entries1015 entries1016 entries1017 = true := by
  cega

/-- The test of the row `1017` passes on the stored numbers of the rows `1016`, `1017`, `1018`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1017 : outerTest entries1016 entries1017 entries1018 = true := by
  cega

/-- The test of the row `1018` passes on the stored numbers of the rows `1017`, `1018`, `1019`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1018 : outerTest entries1017 entries1018 entries1019 = true := by
  cega

/-- The test of the row `1019` passes on the stored numbers of the rows `1018`, `1019`, `1020`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1019 : outerTest entries1018 entries1019 entries1020 = true := by
  cega

/-- The test of the row `1020` passes on the stored numbers of the rows `1019`, `1020`, `1021`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1020 : outerTest entries1019 entries1020 entries1021 = true := by
  cega

/-- The test of the row `1021` passes on the stored numbers of the rows `1020`, `1021`, `1022`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1021 : outerTest entries1020 entries1021 entries1022 = true := by
  cega

/-- The test of the row `1022` passes on the stored numbers of the rows `1021`, `1022`, `1023`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1022 : outerTest entries1021 entries1022 entries1023 = true := by
  cega

/-- The test of the row `1023` passes on the stored numbers of the rows `1022`, `1023`, `1024`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1023 : outerTest entries1022 entries1023 entries1024 = true := by
  cega

/-- The test `rowTest j` passes for `1016 ≤ j ≤ 1023`. -/
theorem tests127_spec (j : ℕ) (ha : 1016 ≤ j) (hb : j ≤ 1023) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1015_eq
      entries1016_eq entries1017_eq test1016
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1016_eq
      entries1017_eq entries1018_eq test1017
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1017_eq
      entries1018_eq entries1019_eq test1018
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1018_eq
      entries1019_eq entries1020_eq test1019
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1019_eq
      entries1020_eq entries1021_eq test1020
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1020_eq
      entries1021_eq entries1022_eq test1021
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1021_eq
      entries1022_eq entries1023_eq test1022
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1022_eq
      entries1023_eq entries1024_eq test1023

end NavierStokes.Nonuniqueness.Exact.November.Strain
