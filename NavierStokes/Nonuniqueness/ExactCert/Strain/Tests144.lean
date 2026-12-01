/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries143
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries144
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries145
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests136

/-!
# The rows 1152 to 1159 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1152` to `1159` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1152` to `test1159` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests144_spec` (one example): `rowTest j` passes for the rows `1152` to `1159`.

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

/-- The test of the row `1152` passes on the stored numbers of the rows `1151`, `1152`, `1153`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1152 : outerTest entries1151 entries1152 entries1153 = true := by
  cega

/-- The test of the row `1153` passes on the stored numbers of the rows `1152`, `1153`, `1154`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1153 : outerTest entries1152 entries1153 entries1154 = true := by
  cega

/-- The test of the row `1154` passes on the stored numbers of the rows `1153`, `1154`, `1155`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1154 : outerTest entries1153 entries1154 entries1155 = true := by
  cega

/-- The test of the row `1155` passes on the stored numbers of the rows `1154`, `1155`, `1156`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1155 : outerTest entries1154 entries1155 entries1156 = true := by
  cega

/-- The test of the row `1156` passes on the stored numbers of the rows `1155`, `1156`, `1157`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1156 : outerTest entries1155 entries1156 entries1157 = true := by
  cega

/-- The test of the row `1157` passes on the stored numbers of the rows `1156`, `1157`, `1158`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1157 : outerTest entries1156 entries1157 entries1158 = true := by
  cega

/-- The test of the row `1158` passes on the stored numbers of the rows `1157`, `1158`, `1159`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1158 : outerTest entries1157 entries1158 entries1159 = true := by
  cega

/-- The test of the row `1159` passes on the stored numbers of the rows `1158`, `1159`, `1160`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1159 : outerTest entries1158 entries1159 entries1160 = true := by
  cega

/-- The test `rowTest j` passes for `1152 ≤ j ≤ 1159`. -/
theorem tests144_spec (j : ℕ) (ha : 1152 ≤ j) (hb : j ≤ 1159) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1151_eq
      entries1152_eq entries1153_eq test1152
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1152_eq
      entries1153_eq entries1154_eq test1153
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1153_eq
      entries1154_eq entries1155_eq test1154
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1154_eq
      entries1155_eq entries1156_eq test1155
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1155_eq
      entries1156_eq entries1157_eq test1156
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1156_eq
      entries1157_eq entries1158_eq test1157
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1157_eq
      entries1158_eq entries1159_eq test1158
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1158_eq
      entries1159_eq entries1160_eq test1159

end NavierStokes.Nonuniqueness.Exact.November.Strain
