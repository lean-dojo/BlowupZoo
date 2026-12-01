/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries114
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries115
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries116
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests107

/-!
# The rows 920 to 927 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `920` to `927` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0920` to `test0927` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests115_spec` (one example): `rowTest j` passes for the rows `920` to `927`.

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

/-- The test of the row `920` passes on the stored numbers of the rows `919`, `920`, `921`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0920 : outerTest entries0919 entries0920 entries0921 = true := by
  cega

/-- The test of the row `921` passes on the stored numbers of the rows `920`, `921`, `922`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0921 : outerTest entries0920 entries0921 entries0922 = true := by
  cega

/-- The test of the row `922` passes on the stored numbers of the rows `921`, `922`, `923`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0922 : outerTest entries0921 entries0922 entries0923 = true := by
  cega

/-- The test of the row `923` passes on the stored numbers of the rows `922`, `923`, `924`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0923 : outerTest entries0922 entries0923 entries0924 = true := by
  cega

/-- The test of the row `924` passes on the stored numbers of the rows `923`, `924`, `925`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0924 : outerTest entries0923 entries0924 entries0925 = true := by
  cega

/-- The test of the row `925` passes on the stored numbers of the rows `924`, `925`, `926`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0925 : outerTest entries0924 entries0925 entries0926 = true := by
  cega

/-- The test of the row `926` passes on the stored numbers of the rows `925`, `926`, `927`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0926 : outerTest entries0925 entries0926 entries0927 = true := by
  cega

/-- The test of the row `927` passes on the stored numbers of the rows `926`, `927`, `928`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0927 : outerTest entries0926 entries0927 entries0928 = true := by
  cega

/-- The test `rowTest j` passes for `920 ≤ j ≤ 927`. -/
theorem tests115_spec (j : ℕ) (ha : 920 ≤ j) (hb : j ≤ 927) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0919_eq
      entries0920_eq entries0921_eq test0920
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0920_eq
      entries0921_eq entries0922_eq test0921
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0921_eq
      entries0922_eq entries0923_eq test0922
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0922_eq
      entries0923_eq entries0924_eq test0923
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0923_eq
      entries0924_eq entries0925_eq test0924
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0924_eq
      entries0925_eq entries0926_eq test0925
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0925_eq
      entries0926_eq entries0927_eq test0926
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0926_eq
      entries0927_eq entries0928_eq test0927

end NavierStokes.Nonuniqueness.Exact.November.Strain
