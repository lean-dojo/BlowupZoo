/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries087
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries088
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner164

/-!
# The rows 704 to 707 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `704` to `707` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0704` to `model0707` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner176_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `704` to `707`.

## Relations

The test is `modelTest` of `Strain/InnerNodes.lean`, and the stored numbers are those of the
`Entries` modules. `InnerRows.lean` joins the rows.

## What stays open

Nothing beyond the tests.

Written by `Computation/Exact/generate-strain-inner.py`; do not edit.
-/

@[expose] public section

-- The kernel checks the declarations one after the other, so that it releases its work on a row
-- before the next row.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

/-- The tests of the row `704` of cells pass on the stored numbers of the rows `703`,
`704`, `705`, `706`. -/
theorem model0704 :
    modelTest 704 0 1410 entries0703 entries0704 entries0705 entries0706 = true := by
  cega

/-- The tests of the row `705` of cells pass on the stored numbers of the rows `704`,
`705`, `706`, `707`. -/
theorem model0705 :
    modelTest 705 0 1410 entries0704 entries0705 entries0706 entries0707 = true := by
  cega

/-- The tests of the row `706` of cells pass on the stored numbers of the rows `705`,
`706`, `707`, `708`. -/
theorem model0706 :
    modelTest 706 0 1410 entries0705 entries0706 entries0707 entries0708 = true := by
  cega

/-- The tests of the row `707` of cells pass on the stored numbers of the rows `706`,
`707`, `708`, `709`. -/
theorem model0707 :
    modelTest 707 0 1410 entries0706 entries0707 entries0708 entries0709 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `704 ≤ j ≤ 707`. -/
theorem inner176_spec (j : ℕ) (ha : 704 ≤ j) (hb : j ≤ 707) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0703_eq entries0704_eq entries0705_eq entries0706_eq
      model0704
  · exact modelTest_of (by decide) entries0704_eq entries0705_eq entries0706_eq entries0707_eq
      model0705
  · exact modelTest_of (by decide) entries0705_eq entries0706_eq entries0707_eq entries0708_eq
      model0706
  · exact modelTest_of (by decide) entries0706_eq entries0707_eq entries0708_eq entries0709_eq
      model0707

end NavierStokes.Nonuniqueness.Exact.November.Strain
