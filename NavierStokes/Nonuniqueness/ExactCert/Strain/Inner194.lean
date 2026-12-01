/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries096
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries097
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner182

/-!
# The rows 776 to 779 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `776` to `779` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0776` to `model0779` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner194_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `776` to `779`.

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

/-- The tests of the row `776` of cells pass on the stored numbers of the rows `775`,
`776`, `777`, `778`. -/
theorem model0776 :
    modelTest 776 0 1410 entries0775 entries0776 entries0777 entries0778 = true := by
  cega

/-- The tests of the row `777` of cells pass on the stored numbers of the rows `776`,
`777`, `778`, `779`. -/
theorem model0777 :
    modelTest 777 0 1410 entries0776 entries0777 entries0778 entries0779 = true := by
  cega

/-- The tests of the row `778` of cells pass on the stored numbers of the rows `777`,
`778`, `779`, `780`. -/
theorem model0778 :
    modelTest 778 0 1410 entries0777 entries0778 entries0779 entries0780 = true := by
  cega

/-- The tests of the row `779` of cells pass on the stored numbers of the rows `778`,
`779`, `780`, `781`. -/
theorem model0779 :
    modelTest 779 0 1410 entries0778 entries0779 entries0780 entries0781 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `776 ≤ j ≤ 779`. -/
theorem inner194_spec (j : ℕ) (ha : 776 ≤ j) (hb : j ≤ 779) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0775_eq entries0776_eq entries0777_eq entries0778_eq
      model0776
  · exact modelTest_of (by decide) entries0776_eq entries0777_eq entries0778_eq entries0779_eq
      model0777
  · exact modelTest_of (by decide) entries0777_eq entries0778_eq entries0779_eq entries0780_eq
      model0778
  · exact modelTest_of (by decide) entries0778_eq entries0779_eq entries0780_eq entries0781_eq
      model0779

end NavierStokes.Nonuniqueness.Exact.November.Strain
