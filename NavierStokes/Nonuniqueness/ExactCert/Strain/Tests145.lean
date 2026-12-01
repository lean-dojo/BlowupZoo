/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries144
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries145
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries146
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests137

/-!
# The rows 1160 to 1167 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1160` to `1167` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1160` to `test1167` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests145_spec` (one example): `rowTest j` passes for the rows `1160` to `1167`.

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

/-- The test of the row `1160` passes on the stored numbers of the rows `1159`, `1160`, `1161`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1160 : outerTest entries1159 entries1160 entries1161 = true := by
  cega

/-- The test of the row `1161` passes on the stored numbers of the rows `1160`, `1161`, `1162`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1161 : outerTest entries1160 entries1161 entries1162 = true := by
  cega

/-- The test of the row `1162` passes on the stored numbers of the rows `1161`, `1162`, `1163`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1162 : outerTest entries1161 entries1162 entries1163 = true := by
  cega

/-- The test of the row `1163` passes on the stored numbers of the rows `1162`, `1163`, `1164`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1163 : outerTest entries1162 entries1163 entries1164 = true := by
  cega

/-- The test of the row `1164` passes on the stored numbers of the rows `1163`, `1164`, `1165`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1164 : outerTest entries1163 entries1164 entries1165 = true := by
  cega

/-- The test of the row `1165` passes on the stored numbers of the rows `1164`, `1165`, `1166`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1165 : outerTest entries1164 entries1165 entries1166 = true := by
  cega

/-- The test of the row `1166` passes on the stored numbers of the rows `1165`, `1166`, `1167`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1166 : outerTest entries1165 entries1166 entries1167 = true := by
  cega

/-- The test of the row `1167` passes on the stored numbers of the rows `1166`, `1167`, `1168`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1167 : outerTest entries1166 entries1167 entries1168 = true := by
  cega

/-- The test `rowTest j` passes for `1160 ≤ j ≤ 1167`. -/
theorem tests145_spec (j : ℕ) (ha : 1160 ≤ j) (hb : j ≤ 1167) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1159_eq
      entries1160_eq entries1161_eq test1160
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1160_eq
      entries1161_eq entries1162_eq test1161
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1161_eq
      entries1162_eq entries1163_eq test1162
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1162_eq
      entries1163_eq entries1164_eq test1163
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1163_eq
      entries1164_eq entries1165_eq test1164
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1164_eq
      entries1165_eq entries1166_eq test1165
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1165_eq
      entries1166_eq entries1167_eq test1166
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1166_eq
      entries1167_eq entries1168_eq test1167

end NavierStokes.Nonuniqueness.Exact.November.Strain
