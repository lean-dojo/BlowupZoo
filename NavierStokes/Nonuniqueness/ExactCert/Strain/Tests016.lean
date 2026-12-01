/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries015
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries016
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries017
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests008

/-!
# The rows 128 to 135 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `128` to `135` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0128` to `test0135` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests016_spec` (one example): `rowTest j` passes for the rows `128` to `135`.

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

/-- The test of the row `128` passes on the stored numbers of the rows `127`, `128`, `129`:
the guard and the second differences. -/
theorem test0128 : innerTest entries0127 entries0128 entries0129 = true := by
  cega

/-- The test of the row `129` passes on the stored numbers of the rows `128`, `129`, `130`:
the guard and the second differences. -/
theorem test0129 : innerTest entries0128 entries0129 entries0130 = true := by
  cega

/-- The test of the row `130` passes on the stored numbers of the rows `129`, `130`, `131`:
the guard and the second differences. -/
theorem test0130 : innerTest entries0129 entries0130 entries0131 = true := by
  cega

/-- The test of the row `131` passes on the stored numbers of the rows `130`, `131`, `132`:
the guard and the second differences. -/
theorem test0131 : innerTest entries0130 entries0131 entries0132 = true := by
  cega

/-- The test of the row `132` passes on the stored numbers of the rows `131`, `132`, `133`:
the guard and the second differences. -/
theorem test0132 : innerTest entries0131 entries0132 entries0133 = true := by
  cega

/-- The test of the row `133` passes on the stored numbers of the rows `132`, `133`, `134`:
the guard and the second differences. -/
theorem test0133 : innerTest entries0132 entries0133 entries0134 = true := by
  cega

/-- The test of the row `134` passes on the stored numbers of the rows `133`, `134`, `135`:
the guard and the second differences. -/
theorem test0134 : innerTest entries0133 entries0134 entries0135 = true := by
  cega

/-- The test of the row `135` passes on the stored numbers of the rows `134`, `135`, `136`:
the guard and the second differences. -/
theorem test0135 : innerTest entries0134 entries0135 entries0136 = true := by
  cega

/-- The test `rowTest j` passes for `128 ≤ j ≤ 135`. -/
theorem tests016_spec (j : ℕ) (ha : 128 ≤ j) (hb : j ≤ 135) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0127_eq
      entries0128_eq entries0129_eq test0128
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0128_eq
      entries0129_eq entries0130_eq test0129
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0129_eq
      entries0130_eq entries0131_eq test0130
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0130_eq
      entries0131_eq entries0132_eq test0131
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0131_eq
      entries0132_eq entries0133_eq test0132
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0132_eq
      entries0133_eq entries0134_eq test0133
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0133_eq
      entries0134_eq entries0135_eq test0134
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0134_eq
      entries0135_eq entries0136_eq test0135

end NavierStokes.Nonuniqueness.Exact.November.Strain
