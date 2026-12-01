/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries091
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries092
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner171

/-!
# The rows 732 to 735 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `732` to `735` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0732` to `model0735` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner183_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `732` to `735`.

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

/-- The tests of the row `732` of cells pass on the stored numbers of the rows `731`,
`732`, `733`, `734`. -/
theorem model0732 :
    modelTest 732 0 1410 entries0731 entries0732 entries0733 entries0734 = true := by
  cega

/-- The tests of the row `733` of cells pass on the stored numbers of the rows `732`,
`733`, `734`, `735`. -/
theorem model0733 :
    modelTest 733 0 1410 entries0732 entries0733 entries0734 entries0735 = true := by
  cega

/-- The tests of the row `734` of cells pass on the stored numbers of the rows `733`,
`734`, `735`, `736`. -/
theorem model0734 :
    modelTest 734 0 1410 entries0733 entries0734 entries0735 entries0736 = true := by
  cega

/-- The tests of the row `735` of cells pass on the stored numbers of the rows `734`,
`735`, `736`, `737`. -/
theorem model0735 :
    modelTest 735 0 1410 entries0734 entries0735 entries0736 entries0737 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `732 ≤ j ≤ 735`. -/
theorem inner183_spec (j : ℕ) (ha : 732 ≤ j) (hb : j ≤ 735) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0731_eq entries0732_eq entries0733_eq entries0734_eq
      model0732
  · exact modelTest_of (by decide) entries0732_eq entries0733_eq entries0734_eq entries0735_eq
      model0733
  · exact modelTest_of (by decide) entries0733_eq entries0734_eq entries0735_eq entries0736_eq
      model0734
  · exact modelTest_of (by decide) entries0734_eq entries0735_eq entries0736_eq entries0737_eq
      model0735

end NavierStokes.Nonuniqueness.Exact.November.Strain
