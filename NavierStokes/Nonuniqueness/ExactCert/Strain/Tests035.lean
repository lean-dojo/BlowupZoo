/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries034
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries035
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries036
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests027

/-!
# The rows 280 to 287 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `280` to `287` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0280` to `test0287` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests035_spec` (one example): `rowTest j` passes for the rows `280` to `287`.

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

/-- The test of the row `280` passes on the stored numbers of the rows `279`, `280`, `281`:
the guard and the second differences. -/
theorem test0280 : innerTest entries0279 entries0280 entries0281 = true := by
  cega

/-- The test of the row `281` passes on the stored numbers of the rows `280`, `281`, `282`:
the guard and the second differences. -/
theorem test0281 : innerTest entries0280 entries0281 entries0282 = true := by
  cega

/-- The test of the row `282` passes on the stored numbers of the rows `281`, `282`, `283`:
the guard and the second differences. -/
theorem test0282 : innerTest entries0281 entries0282 entries0283 = true := by
  cega

/-- The test of the row `283` passes on the stored numbers of the rows `282`, `283`, `284`:
the guard and the second differences. -/
theorem test0283 : innerTest entries0282 entries0283 entries0284 = true := by
  cega

/-- The test of the row `284` passes on the stored numbers of the rows `283`, `284`, `285`:
the guard and the second differences. -/
theorem test0284 : innerTest entries0283 entries0284 entries0285 = true := by
  cega

/-- The test of the row `285` passes on the stored numbers of the rows `284`, `285`, `286`:
the guard and the second differences. -/
theorem test0285 : innerTest entries0284 entries0285 entries0286 = true := by
  cega

/-- The test of the row `286` passes on the stored numbers of the rows `285`, `286`, `287`:
the guard and the second differences. -/
theorem test0286 : innerTest entries0285 entries0286 entries0287 = true := by
  cega

/-- The test of the row `287` passes on the stored numbers of the rows `286`, `287`, `288`:
the guard and the second differences. -/
theorem test0287 : innerTest entries0286 entries0287 entries0288 = true := by
  cega

/-- The test `rowTest j` passes for `280 ≤ j ≤ 287`. -/
theorem tests035_spec (j : ℕ) (ha : 280 ≤ j) (hb : j ≤ 287) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0279_eq
      entries0280_eq entries0281_eq test0280
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0280_eq
      entries0281_eq entries0282_eq test0281
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0281_eq
      entries0282_eq entries0283_eq test0282
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0282_eq
      entries0283_eq entries0284_eq test0283
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0283_eq
      entries0284_eq entries0285_eq test0284
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0284_eq
      entries0285_eq entries0286_eq test0285
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0285_eq
      entries0286_eq entries0287_eq test0286
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0286_eq
      entries0287_eq entries0288_eq test0287

end NavierStokes.Nonuniqueness.Exact.November.Strain
