/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries137
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries138
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries139
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests130

/-!
# The rows 1104 to 1111 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1104` to `1111` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1104` to `test1111` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests138_spec` (one example): `rowTest j` passes for the rows `1104` to `1111`.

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

/-- The test of the row `1104` passes on the stored numbers of the rows `1103`, `1104`, `1105`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1104 : outerTest entries1103 entries1104 entries1105 = true := by
  cega

/-- The test of the row `1105` passes on the stored numbers of the rows `1104`, `1105`, `1106`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1105 : outerTest entries1104 entries1105 entries1106 = true := by
  cega

/-- The test of the row `1106` passes on the stored numbers of the rows `1105`, `1106`, `1107`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1106 : outerTest entries1105 entries1106 entries1107 = true := by
  cega

/-- The test of the row `1107` passes on the stored numbers of the rows `1106`, `1107`, `1108`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1107 : outerTest entries1106 entries1107 entries1108 = true := by
  cega

/-- The test of the row `1108` passes on the stored numbers of the rows `1107`, `1108`, `1109`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1108 : outerTest entries1107 entries1108 entries1109 = true := by
  cega

/-- The test of the row `1109` passes on the stored numbers of the rows `1108`, `1109`, `1110`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1109 : outerTest entries1108 entries1109 entries1110 = true := by
  cega

/-- The test of the row `1110` passes on the stored numbers of the rows `1109`, `1110`, `1111`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1110 : outerTest entries1109 entries1110 entries1111 = true := by
  cega

/-- The test of the row `1111` passes on the stored numbers of the rows `1110`, `1111`, `1112`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1111 : outerTest entries1110 entries1111 entries1112 = true := by
  cega

/-- The test `rowTest j` passes for `1104 ≤ j ≤ 1111`. -/
theorem tests138_spec (j : ℕ) (ha : 1104 ≤ j) (hb : j ≤ 1111) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1103_eq
      entries1104_eq entries1105_eq test1104
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1104_eq
      entries1105_eq entries1106_eq test1105
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1105_eq
      entries1106_eq entries1107_eq test1106
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1106_eq
      entries1107_eq entries1108_eq test1107
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1107_eq
      entries1108_eq entries1109_eq test1108
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1108_eq
      entries1109_eq entries1110_eq test1109
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1109_eq
      entries1110_eq entries1111_eq test1110
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1110_eq
      entries1111_eq entries1112_eq test1111

end NavierStokes.Nonuniqueness.Exact.November.Strain
