/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries107
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries108
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner204

/-!
# The rows 864 to 867 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `864` to `867` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0864` to `model0867` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner216_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `864` to `867`.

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

/-- The tests of the row `864` of cells pass on the stored numbers of the rows `863`,
`864`, `865`, `866`. -/
theorem model0864 :
    modelTest 864 0 1410 entries0863 entries0864 entries0865 entries0866 = true := by
  cega

/-- The tests of the row `865` of cells pass on the stored numbers of the rows `864`,
`865`, `866`, `867`. -/
theorem model0865 :
    modelTest 865 0 1410 entries0864 entries0865 entries0866 entries0867 = true := by
  cega

/-- The tests of the row `866` of cells pass on the stored numbers of the rows `865`,
`866`, `867`, `868`. -/
theorem model0866 :
    modelTest 866 0 1410 entries0865 entries0866 entries0867 entries0868 = true := by
  cega

/-- The tests of the row `867` of cells pass on the stored numbers of the rows `866`,
`867`, `868`, `869`. -/
theorem model0867 :
    modelTest 867 0 1410 entries0866 entries0867 entries0868 entries0869 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `864 ≤ j ≤ 867`. -/
theorem inner216_spec (j : ℕ) (ha : 864 ≤ j) (hb : j ≤ 867) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0863_eq entries0864_eq entries0865_eq entries0866_eq
      model0864
  · exact modelTest_of (by decide) entries0864_eq entries0865_eq entries0866_eq entries0867_eq
      model0865
  · exact modelTest_of (by decide) entries0865_eq entries0866_eq entries0867_eq entries0868_eq
      model0866
  · exact modelTest_of (by decide) entries0866_eq entries0867_eq entries0868_eq entries0869_eq
      model0867

end NavierStokes.Nonuniqueness.Exact.November.Strain
