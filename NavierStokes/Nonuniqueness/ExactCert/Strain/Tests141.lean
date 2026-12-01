/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries140
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries141
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries142
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests133

/-!
# The rows 1128 to 1135 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1128` to `1135` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1128` to `test1135` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests141_spec` (one example): `rowTest j` passes for the rows `1128` to `1135`.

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

/-- The test of the row `1128` passes on the stored numbers of the rows `1127`, `1128`, `1129`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1128 : outerTest entries1127 entries1128 entries1129 = true := by
  cega

/-- The test of the row `1129` passes on the stored numbers of the rows `1128`, `1129`, `1130`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1129 : outerTest entries1128 entries1129 entries1130 = true := by
  cega

/-- The test of the row `1130` passes on the stored numbers of the rows `1129`, `1130`, `1131`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1130 : outerTest entries1129 entries1130 entries1131 = true := by
  cega

/-- The test of the row `1131` passes on the stored numbers of the rows `1130`, `1131`, `1132`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1131 : outerTest entries1130 entries1131 entries1132 = true := by
  cega

/-- The test of the row `1132` passes on the stored numbers of the rows `1131`, `1132`, `1133`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1132 : outerTest entries1131 entries1132 entries1133 = true := by
  cega

/-- The test of the row `1133` passes on the stored numbers of the rows `1132`, `1133`, `1134`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1133 : outerTest entries1132 entries1133 entries1134 = true := by
  cega

/-- The test of the row `1134` passes on the stored numbers of the rows `1133`, `1134`, `1135`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1134 : outerTest entries1133 entries1134 entries1135 = true := by
  cega

/-- The test of the row `1135` passes on the stored numbers of the rows `1134`, `1135`, `1136`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1135 : outerTest entries1134 entries1135 entries1136 = true := by
  cega

/-- The test `rowTest j` passes for `1128 ≤ j ≤ 1135`. -/
theorem tests141_spec (j : ℕ) (ha : 1128 ≤ j) (hb : j ≤ 1135) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1127_eq
      entries1128_eq entries1129_eq test1128
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1128_eq
      entries1129_eq entries1130_eq test1129
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1129_eq
      entries1130_eq entries1131_eq test1130
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1130_eq
      entries1131_eq entries1132_eq test1131
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1131_eq
      entries1132_eq entries1133_eq test1132
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1132_eq
      entries1133_eq entries1134_eq test1133
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1133_eq
      entries1134_eq entries1135_eq test1134
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1134_eq
      entries1135_eq entries1136_eq test1135

end NavierStokes.Nonuniqueness.Exact.November.Strain
