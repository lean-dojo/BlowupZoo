/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries138
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries139
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries140
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests131

/-!
# The rows 1112 to 1119 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1112` to `1119` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1112` to `test1119` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests139_spec` (one example): `rowTest j` passes for the rows `1112` to `1119`.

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

/-- The test of the row `1112` passes on the stored numbers of the rows `1111`, `1112`, `1113`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1112 : outerTest entries1111 entries1112 entries1113 = true := by
  cega

/-- The test of the row `1113` passes on the stored numbers of the rows `1112`, `1113`, `1114`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1113 : outerTest entries1112 entries1113 entries1114 = true := by
  cega

/-- The test of the row `1114` passes on the stored numbers of the rows `1113`, `1114`, `1115`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1114 : outerTest entries1113 entries1114 entries1115 = true := by
  cega

/-- The test of the row `1115` passes on the stored numbers of the rows `1114`, `1115`, `1116`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1115 : outerTest entries1114 entries1115 entries1116 = true := by
  cega

/-- The test of the row `1116` passes on the stored numbers of the rows `1115`, `1116`, `1117`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1116 : outerTest entries1115 entries1116 entries1117 = true := by
  cega

/-- The test of the row `1117` passes on the stored numbers of the rows `1116`, `1117`, `1118`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1117 : outerTest entries1116 entries1117 entries1118 = true := by
  cega

/-- The test of the row `1118` passes on the stored numbers of the rows `1117`, `1118`, `1119`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1118 : outerTest entries1117 entries1118 entries1119 = true := by
  cega

/-- The test of the row `1119` passes on the stored numbers of the rows `1118`, `1119`, `1120`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1119 : outerTest entries1118 entries1119 entries1120 = true := by
  cega

/-- The test `rowTest j` passes for `1112 ≤ j ≤ 1119`. -/
theorem tests139_spec (j : ℕ) (ha : 1112 ≤ j) (hb : j ≤ 1119) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1111_eq
      entries1112_eq entries1113_eq test1112
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1112_eq
      entries1113_eq entries1114_eq test1113
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1113_eq
      entries1114_eq entries1115_eq test1114
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1114_eq
      entries1115_eq entries1116_eq test1115
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1115_eq
      entries1116_eq entries1117_eq test1116
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1116_eq
      entries1117_eq entries1118_eq test1117
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1117_eq
      entries1118_eq entries1119_eq test1118
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1118_eq
      entries1119_eq entries1120_eq test1119

end NavierStokes.Nonuniqueness.Exact.November.Strain
