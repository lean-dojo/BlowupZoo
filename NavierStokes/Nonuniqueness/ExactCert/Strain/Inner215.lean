/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries107
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries108
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner203

/-!
# The rows 860 to 863 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `860` to `863` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0860` to `model0863` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner215_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `860` to `863`.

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

/-- The tests of the row `860` of cells pass on the stored numbers of the rows `859`,
`860`, `861`, `862`. -/
theorem model0860 :
    modelTest 860 0 1410 entries0859 entries0860 entries0861 entries0862 = true := by
  cega

/-- The tests of the row `861` of cells pass on the stored numbers of the rows `860`,
`861`, `862`, `863`. -/
theorem model0861 :
    modelTest 861 0 1410 entries0860 entries0861 entries0862 entries0863 = true := by
  cega

/-- The tests of the row `862` of cells pass on the stored numbers of the rows `861`,
`862`, `863`, `864`. -/
theorem model0862 :
    modelTest 862 0 1410 entries0861 entries0862 entries0863 entries0864 = true := by
  cega

/-- The tests of the row `863` of cells pass on the stored numbers of the rows `862`,
`863`, `864`, `865`. -/
theorem model0863 :
    modelTest 863 0 1410 entries0862 entries0863 entries0864 entries0865 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `860 ≤ j ≤ 863`. -/
theorem inner215_spec (j : ℕ) (ha : 860 ≤ j) (hb : j ≤ 863) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0859_eq entries0860_eq entries0861_eq entries0862_eq
      model0860
  · exact modelTest_of (by decide) entries0860_eq entries0861_eq entries0862_eq entries0863_eq
      model0861
  · exact modelTest_of (by decide) entries0861_eq entries0862_eq entries0863_eq entries0864_eq
      model0862
  · exact modelTest_of (by decide) entries0862_eq entries0863_eq entries0864_eq entries0865_eq
      model0863

end NavierStokes.Nonuniqueness.Exact.November.Strain
