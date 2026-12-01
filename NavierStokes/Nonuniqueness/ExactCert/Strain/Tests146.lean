/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries145
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries146
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries147
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests138

/-!
# The rows 1168 to 1175 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1168` to `1175` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1168` to `test1175` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests146_spec` (one example): `rowTest j` passes for the rows `1168` to `1175`.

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

/-- The test of the row `1168` passes on the stored numbers of the rows `1167`, `1168`, `1169`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1168 : outerTest entries1167 entries1168 entries1169 = true := by
  cega

/-- The test of the row `1169` passes on the stored numbers of the rows `1168`, `1169`, `1170`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1169 : outerTest entries1168 entries1169 entries1170 = true := by
  cega

/-- The test of the row `1170` passes on the stored numbers of the rows `1169`, `1170`, `1171`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1170 : outerTest entries1169 entries1170 entries1171 = true := by
  cega

/-- The test of the row `1171` passes on the stored numbers of the rows `1170`, `1171`, `1172`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1171 : outerTest entries1170 entries1171 entries1172 = true := by
  cega

/-- The test of the row `1172` passes on the stored numbers of the rows `1171`, `1172`, `1173`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1172 : outerTest entries1171 entries1172 entries1173 = true := by
  cega

/-- The test of the row `1173` passes on the stored numbers of the rows `1172`, `1173`, `1174`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1173 : outerTest entries1172 entries1173 entries1174 = true := by
  cega

/-- The test of the row `1174` passes on the stored numbers of the rows `1173`, `1174`, `1175`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1174 : outerTest entries1173 entries1174 entries1175 = true := by
  cega

/-- The test of the row `1175` passes on the stored numbers of the rows `1174`, `1175`, `1176`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1175 : outerTest entries1174 entries1175 entries1176 = true := by
  cega

/-- The test `rowTest j` passes for `1168 ≤ j ≤ 1175`. -/
theorem tests146_spec (j : ℕ) (ha : 1168 ≤ j) (hb : j ≤ 1175) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1167_eq
      entries1168_eq entries1169_eq test1168
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1168_eq
      entries1169_eq entries1170_eq test1169
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1169_eq
      entries1170_eq entries1171_eq test1170
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1170_eq
      entries1171_eq entries1172_eq test1171
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1171_eq
      entries1172_eq entries1173_eq test1172
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1172_eq
      entries1173_eq entries1174_eq test1173
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1173_eq
      entries1174_eq entries1175_eq test1174
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1174_eq
      entries1175_eq entries1176_eq test1175

end NavierStokes.Nonuniqueness.Exact.November.Strain
