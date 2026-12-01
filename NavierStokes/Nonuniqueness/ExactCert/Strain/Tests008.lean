/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries007
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries008
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries009
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests000

/-!
# The rows 64 to 71 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `64` to `71` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0064` to `test0071` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests008_spec` (one example): `rowTest j` passes for the rows `64` to `71`.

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

/-- The test of the row `64` passes on the stored numbers of the rows `63`, `64`, `65`:
the guard and the second differences. -/
theorem test0064 : innerTest entries0063 entries0064 entries0065 = true := by
  cega

/-- The test of the row `65` passes on the stored numbers of the rows `64`, `65`, `66`:
the guard and the second differences. -/
theorem test0065 : innerTest entries0064 entries0065 entries0066 = true := by
  cega

/-- The test of the row `66` passes on the stored numbers of the rows `65`, `66`, `67`:
the guard and the second differences. -/
theorem test0066 : innerTest entries0065 entries0066 entries0067 = true := by
  cega

/-- The test of the row `67` passes on the stored numbers of the rows `66`, `67`, `68`:
the guard and the second differences. -/
theorem test0067 : innerTest entries0066 entries0067 entries0068 = true := by
  cega

/-- The test of the row `68` passes on the stored numbers of the rows `67`, `68`, `69`:
the guard and the second differences. -/
theorem test0068 : innerTest entries0067 entries0068 entries0069 = true := by
  cega

/-- The test of the row `69` passes on the stored numbers of the rows `68`, `69`, `70`:
the guard and the second differences. -/
theorem test0069 : innerTest entries0068 entries0069 entries0070 = true := by
  cega

/-- The test of the row `70` passes on the stored numbers of the rows `69`, `70`, `71`:
the guard and the second differences. -/
theorem test0070 : innerTest entries0069 entries0070 entries0071 = true := by
  cega

/-- The test of the row `71` passes on the stored numbers of the rows `70`, `71`, `72`:
the guard and the second differences. -/
theorem test0071 : innerTest entries0070 entries0071 entries0072 = true := by
  cega

/-- The test `rowTest j` passes for `64 ≤ j ≤ 71`. -/
theorem tests008_spec (j : ℕ) (ha : 64 ≤ j) (hb : j ≤ 71) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0063_eq
      entries0064_eq entries0065_eq test0064
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0064_eq
      entries0065_eq entries0066_eq test0065
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0065_eq
      entries0066_eq entries0067_eq test0066
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0066_eq
      entries0067_eq entries0068_eq test0067
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0067_eq
      entries0068_eq entries0069_eq test0068
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0068_eq
      entries0069_eq entries0070_eq test0069
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0069_eq
      entries0070_eq entries0071_eq test0070
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0070_eq
      entries0071_eq entries0072_eq test0071

end NavierStokes.Nonuniqueness.Exact.November.Strain
