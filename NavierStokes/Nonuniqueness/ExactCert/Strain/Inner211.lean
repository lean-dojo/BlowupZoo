/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries105
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries106
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner199

/-!
# The rows 844 to 847 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `844` to `847` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0844` to `model0847` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner211_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `844` to `847`.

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

/-- The tests of the row `844` of cells pass on the stored numbers of the rows `843`,
`844`, `845`, `846`. -/
theorem model0844 :
    modelTest 844 0 1410 entries0843 entries0844 entries0845 entries0846 = true := by
  cega

/-- The tests of the row `845` of cells pass on the stored numbers of the rows `844`,
`845`, `846`, `847`. -/
theorem model0845 :
    modelTest 845 0 1410 entries0844 entries0845 entries0846 entries0847 = true := by
  cega

/-- The tests of the row `846` of cells pass on the stored numbers of the rows `845`,
`846`, `847`, `848`. -/
theorem model0846 :
    modelTest 846 0 1410 entries0845 entries0846 entries0847 entries0848 = true := by
  cega

/-- The tests of the row `847` of cells pass on the stored numbers of the rows `846`,
`847`, `848`, `849`. -/
theorem model0847 :
    modelTest 847 0 1410 entries0846 entries0847 entries0848 entries0849 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `844 ≤ j ≤ 847`. -/
theorem inner211_spec (j : ℕ) (ha : 844 ≤ j) (hb : j ≤ 847) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0843_eq entries0844_eq entries0845_eq entries0846_eq
      model0844
  · exact modelTest_of (by decide) entries0844_eq entries0845_eq entries0846_eq entries0847_eq
      model0845
  · exact modelTest_of (by decide) entries0845_eq entries0846_eq entries0847_eq entries0848_eq
      model0846
  · exact modelTest_of (by decide) entries0846_eq entries0847_eq entries0848_eq entries0849_eq
      model0847

end NavierStokes.Nonuniqueness.Exact.November.Strain
