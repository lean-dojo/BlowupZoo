/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries147
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries148
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries149
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests140

/-!
# The rows 1184 to 1191 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1184` to `1191` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1184` to `test1191` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests148_spec` (one example): `rowTest j` passes for the rows `1184` to `1191`.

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

/-- The test of the row `1184` passes on the stored numbers of the rows `1183`, `1184`, `1185`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1184 : outerTest entries1183 entries1184 entries1185 = true := by
  cega

/-- The test of the row `1185` passes on the stored numbers of the rows `1184`, `1185`, `1186`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1185 : outerTest entries1184 entries1185 entries1186 = true := by
  cega

/-- The test of the row `1186` passes on the stored numbers of the rows `1185`, `1186`, `1187`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1186 : outerTest entries1185 entries1186 entries1187 = true := by
  cega

/-- The test of the row `1187` passes on the stored numbers of the rows `1186`, `1187`, `1188`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1187 : outerTest entries1186 entries1187 entries1188 = true := by
  cega

/-- The test of the row `1188` passes on the stored numbers of the rows `1187`, `1188`, `1189`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1188 : outerTest entries1187 entries1188 entries1189 = true := by
  cega

/-- The test of the row `1189` passes on the stored numbers of the rows `1188`, `1189`, `1190`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1189 : outerTest entries1188 entries1189 entries1190 = true := by
  cega

/-- The test of the row `1190` passes on the stored numbers of the rows `1189`, `1190`, `1191`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1190 : outerTest entries1189 entries1190 entries1191 = true := by
  cega

/-- The test of the row `1191` passes on the stored numbers of the rows `1190`, `1191`, `1192`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1191 : outerTest entries1190 entries1191 entries1192 = true := by
  cega

/-- The test `rowTest j` passes for `1184 ≤ j ≤ 1191`. -/
theorem tests148_spec (j : ℕ) (ha : 1184 ≤ j) (hb : j ≤ 1191) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1183_eq
      entries1184_eq entries1185_eq test1184
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1184_eq
      entries1185_eq entries1186_eq test1185
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1185_eq
      entries1186_eq entries1187_eq test1186
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1186_eq
      entries1187_eq entries1188_eq test1187
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1187_eq
      entries1188_eq entries1189_eq test1188
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1188_eq
      entries1189_eq entries1190_eq test1189
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1189_eq
      entries1190_eq entries1191_eq test1190
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1190_eq
      entries1191_eq entries1192_eq test1191

end NavierStokes.Nonuniqueness.Exact.November.Strain
