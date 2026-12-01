/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries022
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries023
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner033

/-!
# The rows 180 to 183 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `180` to `183` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0180` to `model0183` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner045_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `180` to `183`.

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

/-- The tests of the row `180` of cells pass on the stored numbers of the rows `179`,
`180`, `181`, `182`. -/
theorem model0180 :
    modelTest 180 0 1410 entries0179 entries0180 entries0181 entries0182 = true := by
  cega

/-- The tests of the row `181` of cells pass on the stored numbers of the rows `180`,
`181`, `182`, `183`. -/
theorem model0181 :
    modelTest 181 0 1410 entries0180 entries0181 entries0182 entries0183 = true := by
  cega

/-- The tests of the row `182` of cells pass on the stored numbers of the rows `181`,
`182`, `183`, `184`. -/
theorem model0182 :
    modelTest 182 0 1410 entries0181 entries0182 entries0183 entries0184 = true := by
  cega

/-- The tests of the row `183` of cells pass on the stored numbers of the rows `182`,
`183`, `184`, `185`. -/
theorem model0183 :
    modelTest 183 0 1410 entries0182 entries0183 entries0184 entries0185 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `180 ≤ j ≤ 183`. -/
theorem inner045_spec (j : ℕ) (ha : 180 ≤ j) (hb : j ≤ 183) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0179_eq entries0180_eq entries0181_eq entries0182_eq
      model0180
  · exact modelTest_of (by decide) entries0180_eq entries0181_eq entries0182_eq entries0183_eq
      model0181
  · exact modelTest_of (by decide) entries0181_eq entries0182_eq entries0183_eq entries0184_eq
      model0182
  · exact modelTest_of (by decide) entries0182_eq entries0183_eq entries0184_eq entries0185_eq
      model0183

end NavierStokes.Nonuniqueness.Exact.November.Strain
