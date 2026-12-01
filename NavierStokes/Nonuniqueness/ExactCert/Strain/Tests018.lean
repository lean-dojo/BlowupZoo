/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries017
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries018
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries019
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests010

/-!
# The rows 144 to 151 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `144` to `151` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0144` to `test0151` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests018_spec` (one example): `rowTest j` passes for the rows `144` to `151`.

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

/-- The test of the row `144` passes on the stored numbers of the rows `143`, `144`, `145`:
the guard and the second differences. -/
theorem test0144 : innerTest entries0143 entries0144 entries0145 = true := by
  cega

/-- The test of the row `145` passes on the stored numbers of the rows `144`, `145`, `146`:
the guard and the second differences. -/
theorem test0145 : innerTest entries0144 entries0145 entries0146 = true := by
  cega

/-- The test of the row `146` passes on the stored numbers of the rows `145`, `146`, `147`:
the guard and the second differences. -/
theorem test0146 : innerTest entries0145 entries0146 entries0147 = true := by
  cega

/-- The test of the row `147` passes on the stored numbers of the rows `146`, `147`, `148`:
the guard and the second differences. -/
theorem test0147 : innerTest entries0146 entries0147 entries0148 = true := by
  cega

/-- The test of the row `148` passes on the stored numbers of the rows `147`, `148`, `149`:
the guard and the second differences. -/
theorem test0148 : innerTest entries0147 entries0148 entries0149 = true := by
  cega

/-- The test of the row `149` passes on the stored numbers of the rows `148`, `149`, `150`:
the guard and the second differences. -/
theorem test0149 : innerTest entries0148 entries0149 entries0150 = true := by
  cega

/-- The test of the row `150` passes on the stored numbers of the rows `149`, `150`, `151`:
the guard and the second differences. -/
theorem test0150 : innerTest entries0149 entries0150 entries0151 = true := by
  cega

/-- The test of the row `151` passes on the stored numbers of the rows `150`, `151`, `152`:
the guard and the second differences. -/
theorem test0151 : innerTest entries0150 entries0151 entries0152 = true := by
  cega

/-- The test `rowTest j` passes for `144 ≤ j ≤ 151`. -/
theorem tests018_spec (j : ℕ) (ha : 144 ≤ j) (hb : j ≤ 151) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0143_eq
      entries0144_eq entries0145_eq test0144
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0144_eq
      entries0145_eq entries0146_eq test0145
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0145_eq
      entries0146_eq entries0147_eq test0146
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0146_eq
      entries0147_eq entries0148_eq test0147
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0147_eq
      entries0148_eq entries0149_eq test0148
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0148_eq
      entries0149_eq entries0150_eq test0149
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0149_eq
      entries0150_eq entries0151_eq test0150
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0150_eq
      entries0151_eq entries0152_eq test0151

end NavierStokes.Nonuniqueness.Exact.November.Strain
