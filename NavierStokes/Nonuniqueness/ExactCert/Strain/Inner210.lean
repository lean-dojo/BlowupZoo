/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries104
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries105
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner198

/-!
# The rows 840 to 843 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `840` to `843` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0840` to `model0843` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner210_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `840` to `843`.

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

/-- The tests of the row `840` of cells pass on the stored numbers of the rows `839`,
`840`, `841`, `842`. -/
theorem model0840 :
    modelTest 840 0 1410 entries0839 entries0840 entries0841 entries0842 = true := by
  cega

/-- The tests of the row `841` of cells pass on the stored numbers of the rows `840`,
`841`, `842`, `843`. -/
theorem model0841 :
    modelTest 841 0 1410 entries0840 entries0841 entries0842 entries0843 = true := by
  cega

/-- The tests of the row `842` of cells pass on the stored numbers of the rows `841`,
`842`, `843`, `844`. -/
theorem model0842 :
    modelTest 842 0 1410 entries0841 entries0842 entries0843 entries0844 = true := by
  cega

/-- The tests of the row `843` of cells pass on the stored numbers of the rows `842`,
`843`, `844`, `845`. -/
theorem model0843 :
    modelTest 843 0 1410 entries0842 entries0843 entries0844 entries0845 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `840 ≤ j ≤ 843`. -/
theorem inner210_spec (j : ℕ) (ha : 840 ≤ j) (hb : j ≤ 843) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0839_eq entries0840_eq entries0841_eq entries0842_eq
      model0840
  · exact modelTest_of (by decide) entries0840_eq entries0841_eq entries0842_eq entries0843_eq
      model0841
  · exact modelTest_of (by decide) entries0841_eq entries0842_eq entries0843_eq entries0844_eq
      model0842
  · exact modelTest_of (by decide) entries0842_eq entries0843_eq entries0844_eq entries0845_eq
      model0843

end NavierStokes.Nonuniqueness.Exact.November.Strain
