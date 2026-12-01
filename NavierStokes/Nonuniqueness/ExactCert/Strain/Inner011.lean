/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries005
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries006
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes

/-!
# The rows 44 to 47 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `44` to `47` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `model0044` to `model0047` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner011_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `44` to `47`.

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

/-- The tests of the row `44` of cells pass on the stored numbers of the rows `43`,
`44`, `45`, `46`. -/
theorem model0044 :
    modelTest 44 0 1410 entries0043 entries0044 entries0045 entries0046 = true := by
  cega

/-- The tests of the row `45` of cells pass on the stored numbers of the rows `44`,
`45`, `46`, `47`. -/
theorem model0045 :
    modelTest 45 0 1410 entries0044 entries0045 entries0046 entries0047 = true := by
  cega

/-- The tests of the row `46` of cells pass on the stored numbers of the rows `45`,
`46`, `47`, `48`. -/
theorem model0046 :
    modelTest 46 0 1410 entries0045 entries0046 entries0047 entries0048 = true := by
  cega

/-- The tests of the row `47` of cells pass on the stored numbers of the rows `46`,
`47`, `48`, `49`. -/
theorem model0047 :
    modelTest 47 0 1410 entries0046 entries0047 entries0048 entries0049 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `44 ≤ j ≤ 47`. -/
theorem inner011_spec (j : ℕ) (ha : 44 ≤ j) (hb : j ≤ 47) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0043_eq entries0044_eq entries0045_eq entries0046_eq
      model0044
  · exact modelTest_of (by decide) entries0044_eq entries0045_eq entries0046_eq entries0047_eq
      model0045
  · exact modelTest_of (by decide) entries0045_eq entries0046_eq entries0047_eq entries0048_eq
      model0046
  · exact modelTest_of (by decide) entries0046_eq entries0047_eq entries0048_eq entries0049_eq
      model0047

end NavierStokes.Nonuniqueness.Exact.November.Strain
