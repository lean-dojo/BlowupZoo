/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries000
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries001
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries002

/-!
# The rows 8 to 15 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `8` to `15` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row.

## Main results

* `test0008` to `test0015` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests001_spec` (one example): `rowTest j` passes for the rows `8` to `15`.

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

/-- The test of the row `8` passes on the stored numbers of the rows `7`, `8`, `9`:
the guard and the second differences. -/
theorem test0008 : innerTest entries0007 entries0008 entries0009 = true := by
  cega

/-- The test of the row `9` passes on the stored numbers of the rows `8`, `9`, `10`:
the guard and the second differences. -/
theorem test0009 : innerTest entries0008 entries0009 entries0010 = true := by
  cega

/-- The test of the row `10` passes on the stored numbers of the rows `9`, `10`, `11`:
the guard and the second differences. -/
theorem test0010 : innerTest entries0009 entries0010 entries0011 = true := by
  cega

/-- The test of the row `11` passes on the stored numbers of the rows `10`, `11`, `12`:
the guard and the second differences. -/
theorem test0011 : innerTest entries0010 entries0011 entries0012 = true := by
  cega

/-- The test of the row `12` passes on the stored numbers of the rows `11`, `12`, `13`:
the guard and the second differences. -/
theorem test0012 : innerTest entries0011 entries0012 entries0013 = true := by
  cega

/-- The test of the row `13` passes on the stored numbers of the rows `12`, `13`, `14`:
the guard and the second differences. -/
theorem test0013 : innerTest entries0012 entries0013 entries0014 = true := by
  cega

/-- The test of the row `14` passes on the stored numbers of the rows `13`, `14`, `15`:
the guard and the second differences. -/
theorem test0014 : innerTest entries0013 entries0014 entries0015 = true := by
  cega

/-- The test of the row `15` passes on the stored numbers of the rows `14`, `15`, `16`:
the guard and the second differences. -/
theorem test0015 : innerTest entries0014 entries0015 entries0016 = true := by
  cega

/-- The test `rowTest j` passes for `8 ≤ j ≤ 15`. -/
theorem tests001_spec (j : ℕ) (ha : 8 ≤ j) (hb : j ≤ 15) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0007_eq
      entries0008_eq entries0009_eq test0008
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0008_eq
      entries0009_eq entries0010_eq test0009
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0009_eq
      entries0010_eq entries0011_eq test0010
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0010_eq
      entries0011_eq entries0012_eq test0011
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0011_eq
      entries0012_eq entries0013_eq test0012
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0012_eq
      entries0013_eq entries0014_eq test0013
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0013_eq
      entries0014_eq entries0015_eq test0014
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0014_eq
      entries0015_eq entries0016_eq test0015

end NavierStokes.Nonuniqueness.Exact.November.Strain
