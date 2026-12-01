/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries034
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries035
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner058

/-!
# The rows 280 to 283 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `280` to `283` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0280` to `model0283` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner070_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `280` to `283`.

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

/-- The tests of the row `280` of cells pass on the stored numbers of the rows `279`,
`280`, `281`, `282`. -/
theorem model0280 :
    modelTest 280 0 1410 entries0279 entries0280 entries0281 entries0282 = true := by
  cega

/-- The tests of the row `281` of cells pass on the stored numbers of the rows `280`,
`281`, `282`, `283`. -/
theorem model0281 :
    modelTest 281 0 1410 entries0280 entries0281 entries0282 entries0283 = true := by
  cega

/-- The tests of the row `282` of cells pass on the stored numbers of the rows `281`,
`282`, `283`, `284`. -/
theorem model0282 :
    modelTest 282 0 1410 entries0281 entries0282 entries0283 entries0284 = true := by
  cega

/-- The tests of the row `283` of cells pass on the stored numbers of the rows `282`,
`283`, `284`, `285`. -/
theorem model0283 :
    modelTest 283 0 1410 entries0282 entries0283 entries0284 entries0285 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `280 ≤ j ≤ 283`. -/
theorem inner070_spec (j : ℕ) (ha : 280 ≤ j) (hb : j ≤ 283) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0279_eq entries0280_eq entries0281_eq entries0282_eq
      model0280
  · exact modelTest_of (by decide) entries0280_eq entries0281_eq entries0282_eq entries0283_eq
      model0281
  · exact modelTest_of (by decide) entries0281_eq entries0282_eq entries0283_eq entries0284_eq
      model0282
  · exact modelTest_of (by decide) entries0282_eq entries0283_eq entries0284_eq entries0285_eq
      model0283

end NavierStokes.Nonuniqueness.Exact.November.Strain
