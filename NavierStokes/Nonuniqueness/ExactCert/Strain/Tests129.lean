/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries128
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries129
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries130
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests121

/-!
# The rows 1032 to 1039 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1032` to `1039` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1032` to `test1039` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests129_spec` (one example): `rowTest j` passes for the rows `1032` to `1039`.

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

/-- The test of the row `1032` passes on the stored numbers of the rows `1031`, `1032`, `1033`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1032 : outerTest entries1031 entries1032 entries1033 = true := by
  cega

/-- The test of the row `1033` passes on the stored numbers of the rows `1032`, `1033`, `1034`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1033 : outerTest entries1032 entries1033 entries1034 = true := by
  cega

/-- The test of the row `1034` passes on the stored numbers of the rows `1033`, `1034`, `1035`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1034 : outerTest entries1033 entries1034 entries1035 = true := by
  cega

/-- The test of the row `1035` passes on the stored numbers of the rows `1034`, `1035`, `1036`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1035 : outerTest entries1034 entries1035 entries1036 = true := by
  cega

/-- The test of the row `1036` passes on the stored numbers of the rows `1035`, `1036`, `1037`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1036 : outerTest entries1035 entries1036 entries1037 = true := by
  cega

/-- The test of the row `1037` passes on the stored numbers of the rows `1036`, `1037`, `1038`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1037 : outerTest entries1036 entries1037 entries1038 = true := by
  cega

/-- The test of the row `1038` passes on the stored numbers of the rows `1037`, `1038`, `1039`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1038 : outerTest entries1037 entries1038 entries1039 = true := by
  cega

/-- The test of the row `1039` passes on the stored numbers of the rows `1038`, `1039`, `1040`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1039 : outerTest entries1038 entries1039 entries1040 = true := by
  cega

/-- The test `rowTest j` passes for `1032 ≤ j ≤ 1039`. -/
theorem tests129_spec (j : ℕ) (ha : 1032 ≤ j) (hb : j ≤ 1039) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1031_eq
      entries1032_eq entries1033_eq test1032
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1032_eq
      entries1033_eq entries1034_eq test1033
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1033_eq
      entries1034_eq entries1035_eq test1034
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1034_eq
      entries1035_eq entries1036_eq test1035
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1035_eq
      entries1036_eq entries1037_eq test1036
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1036_eq
      entries1037_eq entries1038_eq test1037
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1037_eq
      entries1038_eq entries1039_eq test1038
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1038_eq
      entries1039_eq entries1040_eq test1039

end NavierStokes.Nonuniqueness.Exact.November.Strain
