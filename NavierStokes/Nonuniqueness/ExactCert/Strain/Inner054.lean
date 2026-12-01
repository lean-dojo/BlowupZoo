/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries026
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries027
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner042

/-!
# The rows 216 to 219 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `216` to `219` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0216` to `model0219` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner054_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `216` to `219`.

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

/-- The tests of the row `216` of cells pass on the stored numbers of the rows `215`,
`216`, `217`, `218`. -/
theorem model0216 :
    modelTest 216 0 1410 entries0215 entries0216 entries0217 entries0218 = true := by
  cega

/-- The tests of the row `217` of cells pass on the stored numbers of the rows `216`,
`217`, `218`, `219`. -/
theorem model0217 :
    modelTest 217 0 1410 entries0216 entries0217 entries0218 entries0219 = true := by
  cega

/-- The tests of the row `218` of cells pass on the stored numbers of the rows `217`,
`218`, `219`, `220`. -/
theorem model0218 :
    modelTest 218 0 1410 entries0217 entries0218 entries0219 entries0220 = true := by
  cega

/-- The tests of the row `219` of cells pass on the stored numbers of the rows `218`,
`219`, `220`, `221`. -/
theorem model0219 :
    modelTest 219 0 1410 entries0218 entries0219 entries0220 entries0221 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `216 ≤ j ≤ 219`. -/
theorem inner054_spec (j : ℕ) (ha : 216 ≤ j) (hb : j ≤ 219) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0215_eq entries0216_eq entries0217_eq entries0218_eq
      model0216
  · exact modelTest_of (by decide) entries0216_eq entries0217_eq entries0218_eq entries0219_eq
      model0217
  · exact modelTest_of (by decide) entries0217_eq entries0218_eq entries0219_eq entries0220_eq
      model0218
  · exact modelTest_of (by decide) entries0218_eq entries0219_eq entries0220_eq entries0221_eq
      model0219

end NavierStokes.Nonuniqueness.Exact.November.Strain
