/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries095
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries096
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner179

/-!
# The rows 764 to 767 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `764` to `767` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0764` to `model0767` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner191_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `764` to `767`.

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

/-- The tests of the row `764` of cells pass on the stored numbers of the rows `763`,
`764`, `765`, `766`. -/
theorem model0764 :
    modelTest 764 0 1410 entries0763 entries0764 entries0765 entries0766 = true := by
  cega

/-- The tests of the row `765` of cells pass on the stored numbers of the rows `764`,
`765`, `766`, `767`. -/
theorem model0765 :
    modelTest 765 0 1410 entries0764 entries0765 entries0766 entries0767 = true := by
  cega

/-- The tests of the row `766` of cells pass on the stored numbers of the rows `765`,
`766`, `767`, `768`. -/
theorem model0766 :
    modelTest 766 0 1410 entries0765 entries0766 entries0767 entries0768 = true := by
  cega

/-- The tests of the row `767` of cells pass on the stored numbers of the rows `766`,
`767`, `768`, `769`. -/
theorem model0767 :
    modelTest 767 0 1410 entries0766 entries0767 entries0768 entries0769 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `764 ≤ j ≤ 767`. -/
theorem inner191_spec (j : ℕ) (ha : 764 ≤ j) (hb : j ≤ 767) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0763_eq entries0764_eq entries0765_eq entries0766_eq
      model0764
  · exact modelTest_of (by decide) entries0764_eq entries0765_eq entries0766_eq entries0767_eq
      model0765
  · exact modelTest_of (by decide) entries0765_eq entries0766_eq entries0767_eq entries0768_eq
      model0766
  · exact modelTest_of (by decide) entries0766_eq entries0767_eq entries0768_eq entries0769_eq
      model0767

end NavierStokes.Nonuniqueness.Exact.November.Strain
