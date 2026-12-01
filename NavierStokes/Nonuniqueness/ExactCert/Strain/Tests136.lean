/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries135
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries136
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries137
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests128

/-!
# The rows 1088 to 1095 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1088` to `1095` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1088` to `test1095` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests136_spec` (one example): `rowTest j` passes for the rows `1088` to `1095`.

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

/-- The test of the row `1088` passes on the stored numbers of the rows `1087`, `1088`, `1089`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1088 : outerTest entries1087 entries1088 entries1089 = true := by
  cega

/-- The test of the row `1089` passes on the stored numbers of the rows `1088`, `1089`, `1090`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1089 : outerTest entries1088 entries1089 entries1090 = true := by
  cega

/-- The test of the row `1090` passes on the stored numbers of the rows `1089`, `1090`, `1091`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1090 : outerTest entries1089 entries1090 entries1091 = true := by
  cega

/-- The test of the row `1091` passes on the stored numbers of the rows `1090`, `1091`, `1092`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1091 : outerTest entries1090 entries1091 entries1092 = true := by
  cega

/-- The test of the row `1092` passes on the stored numbers of the rows `1091`, `1092`, `1093`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1092 : outerTest entries1091 entries1092 entries1093 = true := by
  cega

/-- The test of the row `1093` passes on the stored numbers of the rows `1092`, `1093`, `1094`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1093 : outerTest entries1092 entries1093 entries1094 = true := by
  cega

/-- The test of the row `1094` passes on the stored numbers of the rows `1093`, `1094`, `1095`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1094 : outerTest entries1093 entries1094 entries1095 = true := by
  cega

/-- The test of the row `1095` passes on the stored numbers of the rows `1094`, `1095`, `1096`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1095 : outerTest entries1094 entries1095 entries1096 = true := by
  cega

/-- The test `rowTest j` passes for `1088 ≤ j ≤ 1095`. -/
theorem tests136_spec (j : ℕ) (ha : 1088 ≤ j) (hb : j ≤ 1095) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1087_eq
      entries1088_eq entries1089_eq test1088
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1088_eq
      entries1089_eq entries1090_eq test1089
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1089_eq
      entries1090_eq entries1091_eq test1090
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1090_eq
      entries1091_eq entries1092_eq test1091
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1091_eq
      entries1092_eq entries1093_eq test1092
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1092_eq
      entries1093_eq entries1094_eq test1093
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1093_eq
      entries1094_eq entries1095_eq test1094
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1094_eq
      entries1095_eq entries1096_eq test1095

end NavierStokes.Nonuniqueness.Exact.November.Strain
