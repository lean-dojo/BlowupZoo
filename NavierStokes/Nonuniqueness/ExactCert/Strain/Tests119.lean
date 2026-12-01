/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries118
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries119
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries120
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests111

/-!
# The rows 952 to 959 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `952` to `959` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0952` to `test0959` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests119_spec` (one example): `rowTest j` passes for the rows `952` to `959`.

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

/-- The test of the row `952` passes on the stored numbers of the rows `951`, `952`, `953`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0952 : outerTest entries0951 entries0952 entries0953 = true := by
  cega

/-- The test of the row `953` passes on the stored numbers of the rows `952`, `953`, `954`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0953 : outerTest entries0952 entries0953 entries0954 = true := by
  cega

/-- The test of the row `954` passes on the stored numbers of the rows `953`, `954`, `955`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0954 : outerTest entries0953 entries0954 entries0955 = true := by
  cega

/-- The test of the row `955` passes on the stored numbers of the rows `954`, `955`, `956`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0955 : outerTest entries0954 entries0955 entries0956 = true := by
  cega

/-- The test of the row `956` passes on the stored numbers of the rows `955`, `956`, `957`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0956 : outerTest entries0955 entries0956 entries0957 = true := by
  cega

/-- The test of the row `957` passes on the stored numbers of the rows `956`, `957`, `958`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0957 : outerTest entries0956 entries0957 entries0958 = true := by
  cega

/-- The test of the row `958` passes on the stored numbers of the rows `957`, `958`, `959`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0958 : outerTest entries0957 entries0958 entries0959 = true := by
  cega

/-- The test of the row `959` passes on the stored numbers of the rows `958`, `959`, `960`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0959 : outerTest entries0958 entries0959 entries0960 = true := by
  cega

/-- The test `rowTest j` passes for `952 ≤ j ≤ 959`. -/
theorem tests119_spec (j : ℕ) (ha : 952 ≤ j) (hb : j ≤ 959) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0951_eq
      entries0952_eq entries0953_eq test0952
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0952_eq
      entries0953_eq entries0954_eq test0953
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0953_eq
      entries0954_eq entries0955_eq test0954
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0954_eq
      entries0955_eq entries0956_eq test0955
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0955_eq
      entries0956_eq entries0957_eq test0956
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0956_eq
      entries0957_eq entries0958_eq test0957
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0957_eq
      entries0958_eq entries0959_eq test0958
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0958_eq
      entries0959_eq entries0960_eq test0959

end NavierStokes.Nonuniqueness.Exact.November.Strain
