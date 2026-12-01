/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries012
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries013
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries014
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests005

/-!
# The rows 104 to 111 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `104` to `111` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0104` to `test0111` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests013_spec` (one example): `rowTest j` passes for the rows `104` to `111`.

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

/-- The test of the row `104` passes on the stored numbers of the rows `103`, `104`, `105`:
the guard and the second differences. -/
theorem test0104 : innerTest entries0103 entries0104 entries0105 = true := by
  cega

/-- The test of the row `105` passes on the stored numbers of the rows `104`, `105`, `106`:
the guard and the second differences. -/
theorem test0105 : innerTest entries0104 entries0105 entries0106 = true := by
  cega

/-- The test of the row `106` passes on the stored numbers of the rows `105`, `106`, `107`:
the guard and the second differences. -/
theorem test0106 : innerTest entries0105 entries0106 entries0107 = true := by
  cega

/-- The test of the row `107` passes on the stored numbers of the rows `106`, `107`, `108`:
the guard and the second differences. -/
theorem test0107 : innerTest entries0106 entries0107 entries0108 = true := by
  cega

/-- The test of the row `108` passes on the stored numbers of the rows `107`, `108`, `109`:
the guard and the second differences. -/
theorem test0108 : innerTest entries0107 entries0108 entries0109 = true := by
  cega

/-- The test of the row `109` passes on the stored numbers of the rows `108`, `109`, `110`:
the guard and the second differences. -/
theorem test0109 : innerTest entries0108 entries0109 entries0110 = true := by
  cega

/-- The test of the row `110` passes on the stored numbers of the rows `109`, `110`, `111`:
the guard and the second differences. -/
theorem test0110 : innerTest entries0109 entries0110 entries0111 = true := by
  cega

/-- The test of the row `111` passes on the stored numbers of the rows `110`, `111`, `112`:
the guard and the second differences. -/
theorem test0111 : innerTest entries0110 entries0111 entries0112 = true := by
  cega

/-- The test `rowTest j` passes for `104 ≤ j ≤ 111`. -/
theorem tests013_spec (j : ℕ) (ha : 104 ≤ j) (hb : j ≤ 111) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0103_eq
      entries0104_eq entries0105_eq test0104
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0104_eq
      entries0105_eq entries0106_eq test0105
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0105_eq
      entries0106_eq entries0107_eq test0106
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0106_eq
      entries0107_eq entries0108_eq test0107
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0107_eq
      entries0108_eq entries0109_eq test0108
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0108_eq
      entries0109_eq entries0110_eq test0109
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0109_eq
      entries0110_eq entries0111_eq test0110
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0110_eq
      entries0111_eq entries0112_eq test0111

end NavierStokes.Nonuniqueness.Exact.November.Strain
