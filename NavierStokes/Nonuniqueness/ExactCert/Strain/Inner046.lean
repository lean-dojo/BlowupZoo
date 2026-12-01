/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries022
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries023
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner034

/-!
# The rows 184 to 187 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `184` to `187` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0184` to `model0187` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner046_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `184` to `187`.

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

/-- The tests of the row `184` of cells pass on the stored numbers of the rows `183`,
`184`, `185`, `186`. -/
theorem model0184 :
    modelTest 184 0 1410 entries0183 entries0184 entries0185 entries0186 = true := by
  cega

/-- The tests of the row `185` of cells pass on the stored numbers of the rows `184`,
`185`, `186`, `187`. -/
theorem model0185 :
    modelTest 185 0 1410 entries0184 entries0185 entries0186 entries0187 = true := by
  cega

/-- The tests of the row `186` of cells pass on the stored numbers of the rows `185`,
`186`, `187`, `188`. -/
theorem model0186 :
    modelTest 186 0 1410 entries0185 entries0186 entries0187 entries0188 = true := by
  cega

/-- The tests of the row `187` of cells pass on the stored numbers of the rows `186`,
`187`, `188`, `189`. -/
theorem model0187 :
    modelTest 187 0 1410 entries0186 entries0187 entries0188 entries0189 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `184 ≤ j ≤ 187`. -/
theorem inner046_spec (j : ℕ) (ha : 184 ≤ j) (hb : j ≤ 187) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0183_eq entries0184_eq entries0185_eq entries0186_eq
      model0184
  · exact modelTest_of (by decide) entries0184_eq entries0185_eq entries0186_eq entries0187_eq
      model0185
  · exact modelTest_of (by decide) entries0185_eq entries0186_eq entries0187_eq entries0188_eq
      model0186
  · exact modelTest_of (by decide) entries0186_eq entries0187_eq entries0188_eq entries0189_eq
      model0187

end NavierStokes.Nonuniqueness.Exact.November.Strain
