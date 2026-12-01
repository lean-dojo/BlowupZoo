/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries013
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries014
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries015
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests006

/-!
# The rows 112 to 119 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `112` to `119` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0112` to `test0119` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests014_spec` (one example): `rowTest j` passes for the rows `112` to `119`.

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

/-- The test of the row `112` passes on the stored numbers of the rows `111`, `112`, `113`:
the guard and the second differences. -/
theorem test0112 : innerTest entries0111 entries0112 entries0113 = true := by
  cega

/-- The test of the row `113` passes on the stored numbers of the rows `112`, `113`, `114`:
the guard and the second differences. -/
theorem test0113 : innerTest entries0112 entries0113 entries0114 = true := by
  cega

/-- The test of the row `114` passes on the stored numbers of the rows `113`, `114`, `115`:
the guard and the second differences. -/
theorem test0114 : innerTest entries0113 entries0114 entries0115 = true := by
  cega

/-- The test of the row `115` passes on the stored numbers of the rows `114`, `115`, `116`:
the guard and the second differences. -/
theorem test0115 : innerTest entries0114 entries0115 entries0116 = true := by
  cega

/-- The test of the row `116` passes on the stored numbers of the rows `115`, `116`, `117`:
the guard and the second differences. -/
theorem test0116 : innerTest entries0115 entries0116 entries0117 = true := by
  cega

/-- The test of the row `117` passes on the stored numbers of the rows `116`, `117`, `118`:
the guard and the second differences. -/
theorem test0117 : innerTest entries0116 entries0117 entries0118 = true := by
  cega

/-- The test of the row `118` passes on the stored numbers of the rows `117`, `118`, `119`:
the guard and the second differences. -/
theorem test0118 : innerTest entries0117 entries0118 entries0119 = true := by
  cega

/-- The test of the row `119` passes on the stored numbers of the rows `118`, `119`, `120`:
the guard and the second differences. -/
theorem test0119 : innerTest entries0118 entries0119 entries0120 = true := by
  cega

/-- The test `rowTest j` passes for `112 ≤ j ≤ 119`. -/
theorem tests014_spec (j : ℕ) (ha : 112 ≤ j) (hb : j ≤ 119) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0111_eq
      entries0112_eq entries0113_eq test0112
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0112_eq
      entries0113_eq entries0114_eq test0113
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0113_eq
      entries0114_eq entries0115_eq test0114
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0114_eq
      entries0115_eq entries0116_eq test0115
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0115_eq
      entries0116_eq entries0117_eq test0116
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0116_eq
      entries0117_eq entries0118_eq test0117
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0117_eq
      entries0118_eq entries0119_eq test0118
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0118_eq
      entries0119_eq entries0120_eq test0119

end NavierStokes.Nonuniqueness.Exact.November.Strain
