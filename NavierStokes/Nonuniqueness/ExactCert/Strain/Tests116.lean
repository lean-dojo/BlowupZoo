/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries115
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries116
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries117
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests108

/-!
# The rows 928 to 935 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `928` to `935` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0928` to `test0935` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests116_spec` (one example): `rowTest j` passes for the rows `928` to `935`.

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

/-- The test of the row `928` passes on the stored numbers of the rows `927`, `928`, `929`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0928 : outerTest entries0927 entries0928 entries0929 = true := by
  cega

/-- The test of the row `929` passes on the stored numbers of the rows `928`, `929`, `930`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0929 : outerTest entries0928 entries0929 entries0930 = true := by
  cega

/-- The test of the row `930` passes on the stored numbers of the rows `929`, `930`, `931`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0930 : outerTest entries0929 entries0930 entries0931 = true := by
  cega

/-- The test of the row `931` passes on the stored numbers of the rows `930`, `931`, `932`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0931 : outerTest entries0930 entries0931 entries0932 = true := by
  cega

/-- The test of the row `932` passes on the stored numbers of the rows `931`, `932`, `933`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0932 : outerTest entries0931 entries0932 entries0933 = true := by
  cega

/-- The test of the row `933` passes on the stored numbers of the rows `932`, `933`, `934`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0933 : outerTest entries0932 entries0933 entries0934 = true := by
  cega

/-- The test of the row `934` passes on the stored numbers of the rows `933`, `934`, `935`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0934 : outerTest entries0933 entries0934 entries0935 = true := by
  cega

/-- The test of the row `935` passes on the stored numbers of the rows `934`, `935`, `936`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0935 : outerTest entries0934 entries0935 entries0936 = true := by
  cega

/-- The test `rowTest j` passes for `928 ≤ j ≤ 935`. -/
theorem tests116_spec (j : ℕ) (ha : 928 ≤ j) (hb : j ≤ 935) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0927_eq
      entries0928_eq entries0929_eq test0928
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0928_eq
      entries0929_eq entries0930_eq test0929
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0929_eq
      entries0930_eq entries0931_eq test0930
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0930_eq
      entries0931_eq entries0932_eq test0931
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0931_eq
      entries0932_eq entries0933_eq test0932
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0932_eq
      entries0933_eq entries0934_eq test0933
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0933_eq
      entries0934_eq entries0935_eq test0934
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0934_eq
      entries0935_eq entries0936_eq test0935

end NavierStokes.Nonuniqueness.Exact.November.Strain
