/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries119
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries120
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries121
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests112

/-!
# The rows 960 to 967 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `960` to `967` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0960` to `test0967` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests120_spec` (one example): `rowTest j` passes for the rows `960` to `967`.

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

/-- The test of the row `960` passes on the stored numbers of the rows `959`, `960`, `961`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0960 : outerTest entries0959 entries0960 entries0961 = true := by
  cega

/-- The test of the row `961` passes on the stored numbers of the rows `960`, `961`, `962`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0961 : outerTest entries0960 entries0961 entries0962 = true := by
  cega

/-- The test of the row `962` passes on the stored numbers of the rows `961`, `962`, `963`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0962 : outerTest entries0961 entries0962 entries0963 = true := by
  cega

/-- The test of the row `963` passes on the stored numbers of the rows `962`, `963`, `964`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0963 : outerTest entries0962 entries0963 entries0964 = true := by
  cega

/-- The test of the row `964` passes on the stored numbers of the rows `963`, `964`, `965`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0964 : outerTest entries0963 entries0964 entries0965 = true := by
  cega

/-- The test of the row `965` passes on the stored numbers of the rows `964`, `965`, `966`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0965 : outerTest entries0964 entries0965 entries0966 = true := by
  cega

/-- The test of the row `966` passes on the stored numbers of the rows `965`, `966`, `967`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0966 : outerTest entries0965 entries0966 entries0967 = true := by
  cega

/-- The test of the row `967` passes on the stored numbers of the rows `966`, `967`, `968`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0967 : outerTest entries0966 entries0967 entries0968 = true := by
  cega

/-- The test `rowTest j` passes for `960 ≤ j ≤ 967`. -/
theorem tests120_spec (j : ℕ) (ha : 960 ≤ j) (hb : j ≤ 967) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0959_eq
      entries0960_eq entries0961_eq test0960
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0960_eq
      entries0961_eq entries0962_eq test0961
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0961_eq
      entries0962_eq entries0963_eq test0962
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0962_eq
      entries0963_eq entries0964_eq test0963
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0963_eq
      entries0964_eq entries0965_eq test0964
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0964_eq
      entries0965_eq entries0966_eq test0965
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0965_eq
      entries0966_eq entries0967_eq test0966
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0966_eq
      entries0967_eq entries0968_eq test0967

end NavierStokes.Nonuniqueness.Exact.November.Strain
