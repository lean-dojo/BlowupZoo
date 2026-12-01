/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries122
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries123
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries124
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests115

/-!
# The rows 984 to 991 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `984` to `991` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0984` to `test0991` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests123_spec` (one example): `rowTest j` passes for the rows `984` to `991`.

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

/-- The test of the row `984` passes on the stored numbers of the rows `983`, `984`, `985`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0984 : outerTest entries0983 entries0984 entries0985 = true := by
  cega

/-- The test of the row `985` passes on the stored numbers of the rows `984`, `985`, `986`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0985 : outerTest entries0984 entries0985 entries0986 = true := by
  cega

/-- The test of the row `986` passes on the stored numbers of the rows `985`, `986`, `987`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0986 : outerTest entries0985 entries0986 entries0987 = true := by
  cega

/-- The test of the row `987` passes on the stored numbers of the rows `986`, `987`, `988`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0987 : outerTest entries0986 entries0987 entries0988 = true := by
  cega

/-- The test of the row `988` passes on the stored numbers of the rows `987`, `988`, `989`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0988 : outerTest entries0987 entries0988 entries0989 = true := by
  cega

/-- The test of the row `989` passes on the stored numbers of the rows `988`, `989`, `990`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0989 : outerTest entries0988 entries0989 entries0990 = true := by
  cega

/-- The test of the row `990` passes on the stored numbers of the rows `989`, `990`, `991`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0990 : outerTest entries0989 entries0990 entries0991 = true := by
  cega

/-- The test of the row `991` passes on the stored numbers of the rows `990`, `991`, `992`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0991 : outerTest entries0990 entries0991 entries0992 = true := by
  cega

/-- The test `rowTest j` passes for `984 ≤ j ≤ 991`. -/
theorem tests123_spec (j : ℕ) (ha : 984 ≤ j) (hb : j ≤ 991) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0983_eq
      entries0984_eq entries0985_eq test0984
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0984_eq
      entries0985_eq entries0986_eq test0985
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0985_eq
      entries0986_eq entries0987_eq test0986
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0986_eq
      entries0987_eq entries0988_eq test0987
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0987_eq
      entries0988_eq entries0989_eq test0988
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0988_eq
      entries0989_eq entries0990_eq test0989
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0989_eq
      entries0990_eq entries0991_eq test0990
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0990_eq
      entries0991_eq entries0992_eq test0991

end NavierStokes.Nonuniqueness.Exact.November.Strain
