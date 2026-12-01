/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries033
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries034
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner056

/-!
# The rows 272 to 275 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `272` to `275` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0272` to `model0275` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner068_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `272` to `275`.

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

/-- The tests of the row `272` of cells pass on the stored numbers of the rows `271`,
`272`, `273`, `274`. -/
theorem model0272 :
    modelTest 272 0 1410 entries0271 entries0272 entries0273 entries0274 = true := by
  cega

/-- The tests of the row `273` of cells pass on the stored numbers of the rows `272`,
`273`, `274`, `275`. -/
theorem model0273 :
    modelTest 273 0 1410 entries0272 entries0273 entries0274 entries0275 = true := by
  cega

/-- The tests of the row `274` of cells pass on the stored numbers of the rows `273`,
`274`, `275`, `276`. -/
theorem model0274 :
    modelTest 274 0 1410 entries0273 entries0274 entries0275 entries0276 = true := by
  cega

/-- The tests of the row `275` of cells pass on the stored numbers of the rows `274`,
`275`, `276`, `277`. -/
theorem model0275 :
    modelTest 275 0 1410 entries0274 entries0275 entries0276 entries0277 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `272 ≤ j ≤ 275`. -/
theorem inner068_spec (j : ℕ) (ha : 272 ≤ j) (hb : j ≤ 275) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0271_eq entries0272_eq entries0273_eq entries0274_eq
      model0272
  · exact modelTest_of (by decide) entries0272_eq entries0273_eq entries0274_eq entries0275_eq
      model0273
  · exact modelTest_of (by decide) entries0273_eq entries0274_eq entries0275_eq entries0276_eq
      model0274
  · exact modelTest_of (by decide) entries0274_eq entries0275_eq entries0276_eq entries0277_eq
      model0275

end NavierStokes.Nonuniqueness.Exact.November.Strain
