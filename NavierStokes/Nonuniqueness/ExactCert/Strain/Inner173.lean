/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries086
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries087
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner161

/-!
# The rows 692 to 695 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `692` to `695` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0692` to `model0695` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner173_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `692` to `695`.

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

/-- The tests of the row `692` of cells pass on the stored numbers of the rows `691`,
`692`, `693`, `694`. -/
theorem model0692 :
    modelTest 692 0 1410 entries0691 entries0692 entries0693 entries0694 = true := by
  cega

/-- The tests of the row `693` of cells pass on the stored numbers of the rows `692`,
`693`, `694`, `695`. -/
theorem model0693 :
    modelTest 693 0 1410 entries0692 entries0693 entries0694 entries0695 = true := by
  cega

/-- The tests of the row `694` of cells pass on the stored numbers of the rows `693`,
`694`, `695`, `696`. -/
theorem model0694 :
    modelTest 694 0 1410 entries0693 entries0694 entries0695 entries0696 = true := by
  cega

/-- The tests of the row `695` of cells pass on the stored numbers of the rows `694`,
`695`, `696`, `697`. -/
theorem model0695 :
    modelTest 695 0 1410 entries0694 entries0695 entries0696 entries0697 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `692 ≤ j ≤ 695`. -/
theorem inner173_spec (j : ℕ) (ha : 692 ≤ j) (hb : j ≤ 695) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0691_eq entries0692_eq entries0693_eq entries0694_eq
      model0692
  · exact modelTest_of (by decide) entries0692_eq entries0693_eq entries0694_eq entries0695_eq
      model0693
  · exact modelTest_of (by decide) entries0693_eq entries0694_eq entries0695_eq entries0696_eq
      model0694
  · exact modelTest_of (by decide) entries0694_eq entries0695_eq entries0696_eq entries0697_eq
      model0695

end NavierStokes.Nonuniqueness.Exact.November.Strain
