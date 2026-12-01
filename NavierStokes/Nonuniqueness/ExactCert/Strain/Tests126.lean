/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries125
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries126
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries127
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests118

/-!
# The rows 1008 to 1015 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `1008` to `1015` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test1008` to `test1015` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests126_spec` (one example): `rowTest j` passes for the rows `1008` to `1015`.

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

/-- The test of the row `1008` passes on the stored numbers of the rows `1007`, `1008`, `1009`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1008 : outerTest entries1007 entries1008 entries1009 = true := by
  cega

/-- The test of the row `1009` passes on the stored numbers of the rows `1008`, `1009`, `1010`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1009 : outerTest entries1008 entries1009 entries1010 = true := by
  cega

/-- The test of the row `1010` passes on the stored numbers of the rows `1009`, `1010`, `1011`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1010 : outerTest entries1009 entries1010 entries1011 = true := by
  cega

/-- The test of the row `1011` passes on the stored numbers of the rows `1010`, `1011`, `1012`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1011 : outerTest entries1010 entries1011 entries1012 = true := by
  cega

/-- The test of the row `1012` passes on the stored numbers of the rows `1011`, `1012`, `1013`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1012 : outerTest entries1011 entries1012 entries1013 = true := by
  cega

/-- The test of the row `1013` passes on the stored numbers of the rows `1012`, `1013`, `1014`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1013 : outerTest entries1012 entries1013 entries1014 = true := by
  cega

/-- The test of the row `1014` passes on the stored numbers of the rows `1013`, `1014`, `1015`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1014 : outerTest entries1013 entries1014 entries1015 = true := by
  cega

/-- The test of the row `1015` passes on the stored numbers of the rows `1014`, `1015`, `1016`:
the guard, the second differences and Sylvester's criterion. -/
theorem test1015 : outerTest entries1014 entries1015 entries1016 = true := by
  cega

/-- The test `rowTest j` passes for `1008 ≤ j ≤ 1015`. -/
theorem tests126_spec (j : ℕ) (ha : 1008 ≤ j) (hb : j ≤ 1015) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1007_eq
      entries1008_eq entries1009_eq test1008
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1008_eq
      entries1009_eq entries1010_eq test1009
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1009_eq
      entries1010_eq entries1011_eq test1010
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1010_eq
      entries1011_eq entries1012_eq test1011
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1011_eq
      entries1012_eq entries1013_eq test1012
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1012_eq
      entries1013_eq entries1014_eq test1013
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1013_eq
      entries1014_eq entries1015_eq test1014
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries1014_eq
      entries1015_eq entries1016_eq test1015

end NavierStokes.Nonuniqueness.Exact.November.Strain
