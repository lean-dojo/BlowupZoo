/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries001
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries002
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries003

/-!
# The rows 16 to 23 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `16` to `23` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row.

## Main results

* `test0016` to `test0023` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests002_spec` (one example): `rowTest j` passes for the rows `16` to `23`.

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

/-- The test of the row `16` passes on the stored numbers of the rows `15`, `16`, `17`:
the guard and the second differences. -/
theorem test0016 : innerTest entries0015 entries0016 entries0017 = true := by
  cega

/-- The test of the row `17` passes on the stored numbers of the rows `16`, `17`, `18`:
the guard and the second differences. -/
theorem test0017 : innerTest entries0016 entries0017 entries0018 = true := by
  cega

/-- The test of the row `18` passes on the stored numbers of the rows `17`, `18`, `19`:
the guard and the second differences. -/
theorem test0018 : innerTest entries0017 entries0018 entries0019 = true := by
  cega

/-- The test of the row `19` passes on the stored numbers of the rows `18`, `19`, `20`:
the guard and the second differences. -/
theorem test0019 : innerTest entries0018 entries0019 entries0020 = true := by
  cega

/-- The test of the row `20` passes on the stored numbers of the rows `19`, `20`, `21`:
the guard and the second differences. -/
theorem test0020 : innerTest entries0019 entries0020 entries0021 = true := by
  cega

/-- The test of the row `21` passes on the stored numbers of the rows `20`, `21`, `22`:
the guard and the second differences. -/
theorem test0021 : innerTest entries0020 entries0021 entries0022 = true := by
  cega

/-- The test of the row `22` passes on the stored numbers of the rows `21`, `22`, `23`:
the guard and the second differences. -/
theorem test0022 : innerTest entries0021 entries0022 entries0023 = true := by
  cega

/-- The test of the row `23` passes on the stored numbers of the rows `22`, `23`, `24`:
the guard and the second differences. -/
theorem test0023 : innerTest entries0022 entries0023 entries0024 = true := by
  cega

/-- The test `rowTest j` passes for `16 ≤ j ≤ 23`. -/
theorem tests002_spec (j : ℕ) (ha : 16 ≤ j) (hb : j ≤ 23) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0015_eq
      entries0016_eq entries0017_eq test0016
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0016_eq
      entries0017_eq entries0018_eq test0017
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0017_eq
      entries0018_eq entries0019_eq test0018
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0018_eq
      entries0019_eq entries0020_eq test0019
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0019_eq
      entries0020_eq entries0021_eq test0020
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0020_eq
      entries0021_eq entries0022_eq test0021
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0021_eq
      entries0022_eq entries0023_eq test0022
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0022_eq
      entries0023_eq entries0024_eq test0023

end NavierStokes.Nonuniqueness.Exact.November.Strain
