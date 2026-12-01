/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries015
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries016
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner019

/-!
# The rows 124 to 127 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `124` to `127` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0124` to `model0127` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner031_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `124` to `127`.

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

/-- The tests of the row `124` of cells pass on the stored numbers of the rows `123`,
`124`, `125`, `126`. -/
theorem model0124 :
    modelTest 124 0 1410 entries0123 entries0124 entries0125 entries0126 = true := by
  cega

/-- The tests of the row `125` of cells pass on the stored numbers of the rows `124`,
`125`, `126`, `127`. -/
theorem model0125 :
    modelTest 125 0 1410 entries0124 entries0125 entries0126 entries0127 = true := by
  cega

/-- The tests of the row `126` of cells pass on the stored numbers of the rows `125`,
`126`, `127`, `128`. -/
theorem model0126 :
    modelTest 126 0 1410 entries0125 entries0126 entries0127 entries0128 = true := by
  cega

/-- The tests of the row `127` of cells pass on the stored numbers of the rows `126`,
`127`, `128`, `129`. -/
theorem model0127 :
    modelTest 127 0 1410 entries0126 entries0127 entries0128 entries0129 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `124 ≤ j ≤ 127`. -/
theorem inner031_spec (j : ℕ) (ha : 124 ≤ j) (hb : j ≤ 127) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0123_eq entries0124_eq entries0125_eq entries0126_eq
      model0124
  · exact modelTest_of (by decide) entries0124_eq entries0125_eq entries0126_eq entries0127_eq
      model0125
  · exact modelTest_of (by decide) entries0125_eq entries0126_eq entries0127_eq entries0128_eq
      model0126
  · exact modelTest_of (by decide) entries0126_eq entries0127_eq entries0128_eq entries0129_eq
      model0127

end NavierStokes.Nonuniqueness.Exact.November.Strain
