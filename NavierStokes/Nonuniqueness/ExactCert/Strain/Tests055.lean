/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries054
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries055
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries056
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests047

/-!
# The rows 440 to 447 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `440` to `447` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0440` to `test0447` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests055_spec` (one example): `rowTest j` passes for the rows `440` to `447`.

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

/-- The test of the row `440` passes on the stored numbers of the rows `439`, `440`, `441`:
the guard and the second differences. -/
theorem test0440 : innerTest entries0439 entries0440 entries0441 = true := by
  cega

/-- The test of the row `441` passes on the stored numbers of the rows `440`, `441`, `442`:
the guard and the second differences. -/
theorem test0441 : innerTest entries0440 entries0441 entries0442 = true := by
  cega

/-- The test of the row `442` passes on the stored numbers of the rows `441`, `442`, `443`:
the guard and the second differences. -/
theorem test0442 : innerTest entries0441 entries0442 entries0443 = true := by
  cega

/-- The test of the row `443` passes on the stored numbers of the rows `442`, `443`, `444`:
the guard and the second differences. -/
theorem test0443 : innerTest entries0442 entries0443 entries0444 = true := by
  cega

/-- The test of the row `444` passes on the stored numbers of the rows `443`, `444`, `445`:
the guard and the second differences. -/
theorem test0444 : innerTest entries0443 entries0444 entries0445 = true := by
  cega

/-- The test of the row `445` passes on the stored numbers of the rows `444`, `445`, `446`:
the guard and the second differences. -/
theorem test0445 : innerTest entries0444 entries0445 entries0446 = true := by
  cega

/-- The test of the row `446` passes on the stored numbers of the rows `445`, `446`, `447`:
the guard and the second differences. -/
theorem test0446 : innerTest entries0445 entries0446 entries0447 = true := by
  cega

/-- The test of the row `447` passes on the stored numbers of the rows `446`, `447`, `448`:
the guard and the second differences. -/
theorem test0447 : innerTest entries0446 entries0447 entries0448 = true := by
  cega

/-- The test `rowTest j` passes for `440 ≤ j ≤ 447`. -/
theorem tests055_spec (j : ℕ) (ha : 440 ≤ j) (hb : j ≤ 447) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0439_eq
      entries0440_eq entries0441_eq test0440
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0440_eq
      entries0441_eq entries0442_eq test0441
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0441_eq
      entries0442_eq entries0443_eq test0442
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0442_eq
      entries0443_eq entries0444_eq test0443
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0443_eq
      entries0444_eq entries0445_eq test0444
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0444_eq
      entries0445_eq entries0446_eq test0445
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0445_eq
      entries0446_eq entries0447_eq test0446
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0446_eq
      entries0447_eq entries0448_eq test0447

end NavierStokes.Nonuniqueness.Exact.November.Strain
