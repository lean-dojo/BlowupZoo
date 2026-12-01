/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries019
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries020
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries021
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests012

/-!
# The rows 160 to 167 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `160` to `167` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0160` to `test0167` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests020_spec` (one example): `rowTest j` passes for the rows `160` to `167`.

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

/-- The test of the row `160` passes on the stored numbers of the rows `159`, `160`, `161`:
the guard and the second differences. -/
theorem test0160 : innerTest entries0159 entries0160 entries0161 = true := by
  cega

/-- The test of the row `161` passes on the stored numbers of the rows `160`, `161`, `162`:
the guard and the second differences. -/
theorem test0161 : innerTest entries0160 entries0161 entries0162 = true := by
  cega

/-- The test of the row `162` passes on the stored numbers of the rows `161`, `162`, `163`:
the guard and the second differences. -/
theorem test0162 : innerTest entries0161 entries0162 entries0163 = true := by
  cega

/-- The test of the row `163` passes on the stored numbers of the rows `162`, `163`, `164`:
the guard and the second differences. -/
theorem test0163 : innerTest entries0162 entries0163 entries0164 = true := by
  cega

/-- The test of the row `164` passes on the stored numbers of the rows `163`, `164`, `165`:
the guard and the second differences. -/
theorem test0164 : innerTest entries0163 entries0164 entries0165 = true := by
  cega

/-- The test of the row `165` passes on the stored numbers of the rows `164`, `165`, `166`:
the guard and the second differences. -/
theorem test0165 : innerTest entries0164 entries0165 entries0166 = true := by
  cega

/-- The test of the row `166` passes on the stored numbers of the rows `165`, `166`, `167`:
the guard and the second differences. -/
theorem test0166 : innerTest entries0165 entries0166 entries0167 = true := by
  cega

/-- The test of the row `167` passes on the stored numbers of the rows `166`, `167`, `168`:
the guard and the second differences. -/
theorem test0167 : innerTest entries0166 entries0167 entries0168 = true := by
  cega

/-- The test `rowTest j` passes for `160 ≤ j ≤ 167`. -/
theorem tests020_spec (j : ℕ) (ha : 160 ≤ j) (hb : j ≤ 167) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0159_eq
      entries0160_eq entries0161_eq test0160
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0160_eq
      entries0161_eq entries0162_eq test0161
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0161_eq
      entries0162_eq entries0163_eq test0162
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0162_eq
      entries0163_eq entries0164_eq test0163
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0163_eq
      entries0164_eq entries0165_eq test0164
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0164_eq
      entries0165_eq entries0166_eq test0165
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0165_eq
      entries0166_eq entries0167_eq test0166
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0166_eq
      entries0167_eq entries0168_eq test0167

end NavierStokes.Nonuniqueness.Exact.November.Strain
