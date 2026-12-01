/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries051
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries052
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner092

/-!
# The rows 416 to 419 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `416` to `419` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0416` to `model0419` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner104_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `416` to `419`.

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

/-- The tests of the row `416` of cells pass on the stored numbers of the rows `415`,
`416`, `417`, `418`. -/
theorem model0416 :
    modelTest 416 0 1410 entries0415 entries0416 entries0417 entries0418 = true := by
  cega

/-- The tests of the row `417` of cells pass on the stored numbers of the rows `416`,
`417`, `418`, `419`. -/
theorem model0417 :
    modelTest 417 0 1410 entries0416 entries0417 entries0418 entries0419 = true := by
  cega

/-- The tests of the row `418` of cells pass on the stored numbers of the rows `417`,
`418`, `419`, `420`. -/
theorem model0418 :
    modelTest 418 0 1410 entries0417 entries0418 entries0419 entries0420 = true := by
  cega

/-- The tests of the row `419` of cells pass on the stored numbers of the rows `418`,
`419`, `420`, `421`. -/
theorem model0419 :
    modelTest 419 0 1410 entries0418 entries0419 entries0420 entries0421 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `416 ≤ j ≤ 419`. -/
theorem inner104_spec (j : ℕ) (ha : 416 ≤ j) (hb : j ≤ 419) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0415_eq entries0416_eq entries0417_eq entries0418_eq
      model0416
  · exact modelTest_of (by decide) entries0416_eq entries0417_eq entries0418_eq entries0419_eq
      model0417
  · exact modelTest_of (by decide) entries0417_eq entries0418_eq entries0419_eq entries0420_eq
      model0418
  · exact modelTest_of (by decide) entries0418_eq entries0419_eq entries0420_eq entries0421_eq
      model0419

end NavierStokes.Nonuniqueness.Exact.November.Strain
