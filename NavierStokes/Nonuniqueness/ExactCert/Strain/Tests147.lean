/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries146
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries147
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries148
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests139

/-!
# The rows 1176 to 1183 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1176` to `1183` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1176` to `test1183` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests147_spec` (one example): `rowTest j` passes for the rows `1176` to `1183`.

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

/-- The test of the row `1176` passes on the stored numbers of the rows `1175`, `1176`, `1177`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1176 : outerTest entries1175 entries1176 entries1177 = true := by
  cega

/-- The test of the row `1177` passes on the stored numbers of the rows `1176`, `1177`, `1178`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1177 : outerTest entries1176 entries1177 entries1178 = true := by
  cega

/-- The test of the row `1178` passes on the stored numbers of the rows `1177`, `1178`, `1179`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1178 : outerTest entries1177 entries1178 entries1179 = true := by
  cega

/-- The test of the row `1179` passes on the stored numbers of the rows `1178`, `1179`, `1180`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1179 : outerTest entries1178 entries1179 entries1180 = true := by
  cega

/-- The test of the row `1180` passes on the stored numbers of the rows `1179`, `1180`, `1181`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1180 : outerTest entries1179 entries1180 entries1181 = true := by
  cega

/-- The test of the row `1181` passes on the stored numbers of the rows `1180`, `1181`, `1182`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1181 : outerTest entries1180 entries1181 entries1182 = true := by
  cega

/-- The test of the row `1182` passes on the stored numbers of the rows `1181`, `1182`, `1183`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1182 : outerTest entries1181 entries1182 entries1183 = true := by
  cega

/-- The test of the row `1183` passes on the stored numbers of the rows `1182`, `1183`, `1184`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1183 : outerTest entries1182 entries1183 entries1184 = true := by
  cega

/-- The test `rowTest j` passes for `1176 ≤ j ≤ 1183`. -/
theorem tests147_spec (j : ℕ) (ha : 1176 ≤ j) (hb : j ≤ 1183) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1175_eq
      entries1176_eq entries1177_eq test1176
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1176_eq
      entries1177_eq entries1178_eq test1177
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1177_eq
      entries1178_eq entries1179_eq test1178
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1178_eq
      entries1179_eq entries1180_eq test1179
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1179_eq
      entries1180_eq entries1181_eq test1180
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1180_eq
      entries1181_eq entries1182_eq test1181
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1181_eq
      entries1182_eq entries1183_eq test1182
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1182_eq
      entries1183_eq entries1184_eq test1183

end NavierStokes.Nonuniqueness.Exact.November.Strain
