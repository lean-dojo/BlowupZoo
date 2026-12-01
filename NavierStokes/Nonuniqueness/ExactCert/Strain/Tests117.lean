/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries116
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries117
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries118
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests109

/-!
# The rows 936 to 943 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `936` to `943` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0936` to `test0943` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests117_spec` (one example): `rowTest j` passes for the rows `936` to `943`.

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

/-- The test of the row `936` passes on the stored numbers of the rows `935`, `936`, `937`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0936 : outerTest entries0935 entries0936 entries0937 = true := by
  cega

/-- The test of the row `937` passes on the stored numbers of the rows `936`, `937`, `938`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0937 : outerTest entries0936 entries0937 entries0938 = true := by
  cega

/-- The test of the row `938` passes on the stored numbers of the rows `937`, `938`, `939`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0938 : outerTest entries0937 entries0938 entries0939 = true := by
  cega

/-- The test of the row `939` passes on the stored numbers of the rows `938`, `939`, `940`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0939 : outerTest entries0938 entries0939 entries0940 = true := by
  cega

/-- The test of the row `940` passes on the stored numbers of the rows `939`, `940`, `941`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0940 : outerTest entries0939 entries0940 entries0941 = true := by
  cega

/-- The test of the row `941` passes on the stored numbers of the rows `940`, `941`, `942`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0941 : outerTest entries0940 entries0941 entries0942 = true := by
  cega

/-- The test of the row `942` passes on the stored numbers of the rows `941`, `942`, `943`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0942 : outerTest entries0941 entries0942 entries0943 = true := by
  cega

/-- The test of the row `943` passes on the stored numbers of the rows `942`, `943`, `944`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0943 : outerTest entries0942 entries0943 entries0944 = true := by
  cega

/-- The test `rowTest j` passes for `936 ≤ j ≤ 943`. -/
theorem tests117_spec (j : ℕ) (ha : 936 ≤ j) (hb : j ≤ 943) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0935_eq
      entries0936_eq entries0937_eq test0936
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0936_eq
      entries0937_eq entries0938_eq test0937
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0937_eq
      entries0938_eq entries0939_eq test0938
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0938_eq
      entries0939_eq entries0940_eq test0939
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0939_eq
      entries0940_eq entries0941_eq test0940
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0940_eq
      entries0941_eq entries0942_eq test0941
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0941_eq
      entries0942_eq entries0943_eq test0942
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0942_eq
      entries0943_eq entries0944_eq test0943

end NavierStokes.Nonuniqueness.Exact.November.Strain
