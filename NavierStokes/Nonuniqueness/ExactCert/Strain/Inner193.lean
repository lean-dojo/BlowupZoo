/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries096
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries097
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner181

/-!
# The rows 772 to 775 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `772` to `775` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0772` to `model0775` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner193_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `772` to `775`.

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

/-- The tests of the row `772` of cells pass on the stored numbers of the rows `771`,
`772`, `773`, `774`. -/
theorem model0772 :
    modelTest 772 0 1410 entries0771 entries0772 entries0773 entries0774 = true := by
  cega

/-- The tests of the row `773` of cells pass on the stored numbers of the rows `772`,
`773`, `774`, `775`. -/
theorem model0773 :
    modelTest 773 0 1410 entries0772 entries0773 entries0774 entries0775 = true := by
  cega

/-- The tests of the row `774` of cells pass on the stored numbers of the rows `773`,
`774`, `775`, `776`. -/
theorem model0774 :
    modelTest 774 0 1410 entries0773 entries0774 entries0775 entries0776 = true := by
  cega

/-- The tests of the row `775` of cells pass on the stored numbers of the rows `774`,
`775`, `776`, `777`. -/
theorem model0775 :
    modelTest 775 0 1410 entries0774 entries0775 entries0776 entries0777 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `772 ≤ j ≤ 775`. -/
theorem inner193_spec (j : ℕ) (ha : 772 ≤ j) (hb : j ≤ 775) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0771_eq entries0772_eq entries0773_eq entries0774_eq
      model0772
  · exact modelTest_of (by decide) entries0772_eq entries0773_eq entries0774_eq entries0775_eq
      model0773
  · exact modelTest_of (by decide) entries0773_eq entries0774_eq entries0775_eq entries0776_eq
      model0774
  · exact modelTest_of (by decide) entries0774_eq entries0775_eq entries0776_eq entries0777_eq
      model0775

end NavierStokes.Nonuniqueness.Exact.November.Strain
