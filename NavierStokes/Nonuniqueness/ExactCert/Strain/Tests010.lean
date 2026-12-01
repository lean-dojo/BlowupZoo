/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries009
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries010
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries011
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests002

/-!
# The rows 80 to 87 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `80` to `87` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0080` to `test0087` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests010_spec` (one example): `rowTest j` passes for the rows `80` to `87`.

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

/-- The test of the row `80` passes on the stored numbers of the rows `79`, `80`, `81`:
the guard and the second differences. -/
theorem test0080 : innerTest entries0079 entries0080 entries0081 = true := by
  cega

/-- The test of the row `81` passes on the stored numbers of the rows `80`, `81`, `82`:
the guard and the second differences. -/
theorem test0081 : innerTest entries0080 entries0081 entries0082 = true := by
  cega

/-- The test of the row `82` passes on the stored numbers of the rows `81`, `82`, `83`:
the guard and the second differences. -/
theorem test0082 : innerTest entries0081 entries0082 entries0083 = true := by
  cega

/-- The test of the row `83` passes on the stored numbers of the rows `82`, `83`, `84`:
the guard and the second differences. -/
theorem test0083 : innerTest entries0082 entries0083 entries0084 = true := by
  cega

/-- The test of the row `84` passes on the stored numbers of the rows `83`, `84`, `85`:
the guard and the second differences. -/
theorem test0084 : innerTest entries0083 entries0084 entries0085 = true := by
  cega

/-- The test of the row `85` passes on the stored numbers of the rows `84`, `85`, `86`:
the guard and the second differences. -/
theorem test0085 : innerTest entries0084 entries0085 entries0086 = true := by
  cega

/-- The test of the row `86` passes on the stored numbers of the rows `85`, `86`, `87`:
the guard and the second differences. -/
theorem test0086 : innerTest entries0085 entries0086 entries0087 = true := by
  cega

/-- The test of the row `87` passes on the stored numbers of the rows `86`, `87`, `88`:
the guard and the second differences. -/
theorem test0087 : innerTest entries0086 entries0087 entries0088 = true := by
  cega

/-- The test `rowTest j` passes for `80 ≤ j ≤ 87`. -/
theorem tests010_spec (j : ℕ) (ha : 80 ≤ j) (hb : j ≤ 87) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0079_eq
      entries0080_eq entries0081_eq test0080
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0080_eq
      entries0081_eq entries0082_eq test0081
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0081_eq
      entries0082_eq entries0083_eq test0082
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0082_eq
      entries0083_eq entries0084_eq test0083
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0083_eq
      entries0084_eq entries0085_eq test0084
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0084_eq
      entries0085_eq entries0086_eq test0085
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0085_eq
      entries0086_eq entries0087_eq test0086
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0086_eq
      entries0087_eq entries0088_eq test0087

end NavierStokes.Nonuniqueness.Exact.November.Strain
