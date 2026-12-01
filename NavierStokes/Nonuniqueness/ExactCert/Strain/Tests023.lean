/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries022
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries023
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries024
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests015

/-!
# The rows 184 to 191 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `184` to `191` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0184` to `test0191` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests023_spec` (one example): `rowTest j` passes for the rows `184` to `191`.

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

/-- The test of the row `184` passes on the stored numbers of the rows `183`, `184`, `185`:
the guard and the second differences. -/
theorem test0184 : innerTest entries0183 entries0184 entries0185 = true := by
  cega

/-- The test of the row `185` passes on the stored numbers of the rows `184`, `185`, `186`:
the guard and the second differences. -/
theorem test0185 : innerTest entries0184 entries0185 entries0186 = true := by
  cega

/-- The test of the row `186` passes on the stored numbers of the rows `185`, `186`, `187`:
the guard and the second differences. -/
theorem test0186 : innerTest entries0185 entries0186 entries0187 = true := by
  cega

/-- The test of the row `187` passes on the stored numbers of the rows `186`, `187`, `188`:
the guard and the second differences. -/
theorem test0187 : innerTest entries0186 entries0187 entries0188 = true := by
  cega

/-- The test of the row `188` passes on the stored numbers of the rows `187`, `188`, `189`:
the guard and the second differences. -/
theorem test0188 : innerTest entries0187 entries0188 entries0189 = true := by
  cega

/-- The test of the row `189` passes on the stored numbers of the rows `188`, `189`, `190`:
the guard and the second differences. -/
theorem test0189 : innerTest entries0188 entries0189 entries0190 = true := by
  cega

/-- The test of the row `190` passes on the stored numbers of the rows `189`, `190`, `191`:
the guard and the second differences. -/
theorem test0190 : innerTest entries0189 entries0190 entries0191 = true := by
  cega

/-- The test of the row `191` passes on the stored numbers of the rows `190`, `191`, `192`:
the guard and the second differences. -/
theorem test0191 : innerTest entries0190 entries0191 entries0192 = true := by
  cega

/-- The test `rowTest j` passes for `184 ≤ j ≤ 191`. -/
theorem tests023_spec (j : ℕ) (ha : 184 ≤ j) (hb : j ≤ 191) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0183_eq
      entries0184_eq entries0185_eq test0184
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0184_eq
      entries0185_eq entries0186_eq test0185
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0185_eq
      entries0186_eq entries0187_eq test0186
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0186_eq
      entries0187_eq entries0188_eq test0187
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0187_eq
      entries0188_eq entries0189_eq test0188
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0188_eq
      entries0189_eq entries0190_eq test0189
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0189_eq
      entries0190_eq entries0191_eq test0190
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0190_eq
      entries0191_eq entries0192_eq test0191

end NavierStokes.Nonuniqueness.Exact.November.Strain
