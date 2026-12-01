/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries127
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries128
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries129
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests120

/-!
# The rows 1024 to 1031 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1024` to `1031` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1024` to `test1031` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests128_spec` (one example): `rowTest j` passes for the rows `1024` to `1031`.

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

/-- The test of the row `1024` passes on the stored numbers of the rows `1023`, `1024`, `1025`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1024 : outerTest entries1023 entries1024 entries1025 = true := by
  cega

/-- The test of the row `1025` passes on the stored numbers of the rows `1024`, `1025`, `1026`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1025 : outerTest entries1024 entries1025 entries1026 = true := by
  cega

/-- The test of the row `1026` passes on the stored numbers of the rows `1025`, `1026`, `1027`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1026 : outerTest entries1025 entries1026 entries1027 = true := by
  cega

/-- The test of the row `1027` passes on the stored numbers of the rows `1026`, `1027`, `1028`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1027 : outerTest entries1026 entries1027 entries1028 = true := by
  cega

/-- The test of the row `1028` passes on the stored numbers of the rows `1027`, `1028`, `1029`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1028 : outerTest entries1027 entries1028 entries1029 = true := by
  cega

/-- The test of the row `1029` passes on the stored numbers of the rows `1028`, `1029`, `1030`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1029 : outerTest entries1028 entries1029 entries1030 = true := by
  cega

/-- The test of the row `1030` passes on the stored numbers of the rows `1029`, `1030`, `1031`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1030 : outerTest entries1029 entries1030 entries1031 = true := by
  cega

/-- The test of the row `1031` passes on the stored numbers of the rows `1030`, `1031`, `1032`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1031 : outerTest entries1030 entries1031 entries1032 = true := by
  cega

/-- The test `rowTest j` passes for `1024 ≤ j ≤ 1031`. -/
theorem tests128_spec (j : ℕ) (ha : 1024 ≤ j) (hb : j ≤ 1031) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1023_eq
      entries1024_eq entries1025_eq test1024
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1024_eq
      entries1025_eq entries1026_eq test1025
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1025_eq
      entries1026_eq entries1027_eq test1026
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1026_eq
      entries1027_eq entries1028_eq test1027
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1027_eq
      entries1028_eq entries1029_eq test1028
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1028_eq
      entries1029_eq entries1030_eq test1029
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1029_eq
      entries1030_eq entries1031_eq test1030
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1030_eq
      entries1031_eq entries1032_eq test1031

end NavierStokes.Nonuniqueness.Exact.November.Strain
