/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries142
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries143
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries144
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests135

/-!
# The rows 1144 to 1151 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1144` to `1151` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1144` to `test1151` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests143_spec` (one example): `rowTest j` passes for the rows `1144` to `1151`.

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

/-- The test of the row `1144` passes on the stored numbers of the rows `1143`, `1144`, `1145`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1144 : outerTest entries1143 entries1144 entries1145 = true := by
  cega

/-- The test of the row `1145` passes on the stored numbers of the rows `1144`, `1145`, `1146`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1145 : outerTest entries1144 entries1145 entries1146 = true := by
  cega

/-- The test of the row `1146` passes on the stored numbers of the rows `1145`, `1146`, `1147`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1146 : outerTest entries1145 entries1146 entries1147 = true := by
  cega

/-- The test of the row `1147` passes on the stored numbers of the rows `1146`, `1147`, `1148`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1147 : outerTest entries1146 entries1147 entries1148 = true := by
  cega

/-- The test of the row `1148` passes on the stored numbers of the rows `1147`, `1148`, `1149`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1148 : outerTest entries1147 entries1148 entries1149 = true := by
  cega

/-- The test of the row `1149` passes on the stored numbers of the rows `1148`, `1149`, `1150`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1149 : outerTest entries1148 entries1149 entries1150 = true := by
  cega

/-- The test of the row `1150` passes on the stored numbers of the rows `1149`, `1150`, `1151`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1150 : outerTest entries1149 entries1150 entries1151 = true := by
  cega

/-- The test of the row `1151` passes on the stored numbers of the rows `1150`, `1151`, `1152`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1151 : outerTest entries1150 entries1151 entries1152 = true := by
  cega

/-- The test `rowTest j` passes for `1144 ≤ j ≤ 1151`. -/
theorem tests143_spec (j : ℕ) (ha : 1144 ≤ j) (hb : j ≤ 1151) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1143_eq
      entries1144_eq entries1145_eq test1144
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1144_eq
      entries1145_eq entries1146_eq test1145
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1145_eq
      entries1146_eq entries1147_eq test1146
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1146_eq
      entries1147_eq entries1148_eq test1147
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1147_eq
      entries1148_eq entries1149_eq test1148
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1148_eq
      entries1149_eq entries1150_eq test1149
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1149_eq
      entries1150_eq entries1151_eq test1150
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1150_eq
      entries1151_eq entries1152_eq test1151

end NavierStokes.Nonuniqueness.Exact.November.Strain
