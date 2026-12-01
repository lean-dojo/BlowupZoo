/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries021
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries022
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries023
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests014

/-!
# The rows 176 to 183 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `176` to `183` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0176` to `test0183` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests022_spec` (one example): `rowTest j` passes for the rows `176` to `183`.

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

/-- The test of the row `176` passes on the stored numbers of the rows `175`, `176`, `177`:
the guard and the second differences. -/
theorem test0176 : innerTest entries0175 entries0176 entries0177 = true := by
  cega

/-- The test of the row `177` passes on the stored numbers of the rows `176`, `177`, `178`:
the guard and the second differences. -/
theorem test0177 : innerTest entries0176 entries0177 entries0178 = true := by
  cega

/-- The test of the row `178` passes on the stored numbers of the rows `177`, `178`, `179`:
the guard and the second differences. -/
theorem test0178 : innerTest entries0177 entries0178 entries0179 = true := by
  cega

/-- The test of the row `179` passes on the stored numbers of the rows `178`, `179`, `180`:
the guard and the second differences. -/
theorem test0179 : innerTest entries0178 entries0179 entries0180 = true := by
  cega

/-- The test of the row `180` passes on the stored numbers of the rows `179`, `180`, `181`:
the guard and the second differences. -/
theorem test0180 : innerTest entries0179 entries0180 entries0181 = true := by
  cega

/-- The test of the row `181` passes on the stored numbers of the rows `180`, `181`, `182`:
the guard and the second differences. -/
theorem test0181 : innerTest entries0180 entries0181 entries0182 = true := by
  cega

/-- The test of the row `182` passes on the stored numbers of the rows `181`, `182`, `183`:
the guard and the second differences. -/
theorem test0182 : innerTest entries0181 entries0182 entries0183 = true := by
  cega

/-- The test of the row `183` passes on the stored numbers of the rows `182`, `183`, `184`:
the guard and the second differences. -/
theorem test0183 : innerTest entries0182 entries0183 entries0184 = true := by
  cega

/-- The test `rowTest j` passes for `176 ≤ j ≤ 183`. -/
theorem tests022_spec (j : ℕ) (ha : 176 ≤ j) (hb : j ≤ 183) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0175_eq
      entries0176_eq entries0177_eq test0176
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0176_eq
      entries0177_eq entries0178_eq test0177
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0177_eq
      entries0178_eq entries0179_eq test0178
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0178_eq
      entries0179_eq entries0180_eq test0179
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0179_eq
      entries0180_eq entries0181_eq test0180
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0180_eq
      entries0181_eq entries0182_eq test0181
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0181_eq
      entries0182_eq entries0183_eq test0182
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0182_eq
      entries0183_eq entries0184_eq test0183

end NavierStokes.Nonuniqueness.Exact.November.Strain
