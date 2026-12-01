/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries049
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries050
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries051
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests042

/-!
# The rows 400 to 407 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `400` to `407` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0400` to `test0407` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests050_spec` (one example): `rowTest j` passes for the rows `400` to `407`.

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

/-- The test of the row `400` passes on the stored numbers of the rows `399`, `400`, `401`:
the guard and the second differences. -/
theorem test0400 : innerTest entries0399 entries0400 entries0401 = true := by
  cega

/-- The test of the row `401` passes on the stored numbers of the rows `400`, `401`, `402`:
the guard and the second differences. -/
theorem test0401 : innerTest entries0400 entries0401 entries0402 = true := by
  cega

/-- The test of the row `402` passes on the stored numbers of the rows `401`, `402`, `403`:
the guard and the second differences. -/
theorem test0402 : innerTest entries0401 entries0402 entries0403 = true := by
  cega

/-- The test of the row `403` passes on the stored numbers of the rows `402`, `403`, `404`:
the guard and the second differences. -/
theorem test0403 : innerTest entries0402 entries0403 entries0404 = true := by
  cega

/-- The test of the row `404` passes on the stored numbers of the rows `403`, `404`, `405`:
the guard and the second differences. -/
theorem test0404 : innerTest entries0403 entries0404 entries0405 = true := by
  cega

/-- The test of the row `405` passes on the stored numbers of the rows `404`, `405`, `406`:
the guard and the second differences. -/
theorem test0405 : innerTest entries0404 entries0405 entries0406 = true := by
  cega

/-- The test of the row `406` passes on the stored numbers of the rows `405`, `406`, `407`:
the guard and the second differences. -/
theorem test0406 : innerTest entries0405 entries0406 entries0407 = true := by
  cega

/-- The test of the row `407` passes on the stored numbers of the rows `406`, `407`, `408`:
the guard and the second differences. -/
theorem test0407 : innerTest entries0406 entries0407 entries0408 = true := by
  cega

/-- The test `rowTest j` passes for `400 ≤ j ≤ 407`. -/
theorem tests050_spec (j : ℕ) (ha : 400 ≤ j) (hb : j ≤ 407) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0399_eq
      entries0400_eq entries0401_eq test0400
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0400_eq
      entries0401_eq entries0402_eq test0401
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0401_eq
      entries0402_eq entries0403_eq test0402
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0402_eq
      entries0403_eq entries0404_eq test0403
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0403_eq
      entries0404_eq entries0405_eq test0404
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0404_eq
      entries0405_eq entries0406_eq test0405
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0405_eq
      entries0406_eq entries0407_eq test0406
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0406_eq
      entries0407_eq entries0408_eq test0407

end NavierStokes.Nonuniqueness.Exact.November.Strain
