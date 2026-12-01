/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries023
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries024
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner035

/-!
# The rows 188 to 191 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `188` to `191` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0188` to `model0191` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner047_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `188` to `191`.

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

/-- The tests of the row `188` of cells pass on the stored numbers of the rows `187`,
`188`, `189`, `190`. -/
theorem model0188 :
    modelTest 188 0 1410 entries0187 entries0188 entries0189 entries0190 = true := by
  cega

/-- The tests of the row `189` of cells pass on the stored numbers of the rows `188`,
`189`, `190`, `191`. -/
theorem model0189 :
    modelTest 189 0 1410 entries0188 entries0189 entries0190 entries0191 = true := by
  cega

/-- The tests of the row `190` of cells pass on the stored numbers of the rows `189`,
`190`, `191`, `192`. -/
theorem model0190 :
    modelTest 190 0 1410 entries0189 entries0190 entries0191 entries0192 = true := by
  cega

/-- The tests of the row `191` of cells pass on the stored numbers of the rows `190`,
`191`, `192`, `193`. -/
theorem model0191 :
    modelTest 191 0 1410 entries0190 entries0191 entries0192 entries0193 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `188 ≤ j ≤ 191`. -/
theorem inner047_spec (j : ℕ) (ha : 188 ≤ j) (hb : j ≤ 191) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0187_eq entries0188_eq entries0189_eq entries0190_eq
      model0188
  · exact modelTest_of (by decide) entries0188_eq entries0189_eq entries0190_eq entries0191_eq
      model0189
  · exact modelTest_of (by decide) entries0189_eq entries0190_eq entries0191_eq entries0192_eq
      model0190
  · exact modelTest_of (by decide) entries0190_eq entries0191_eq entries0192_eq entries0193_eq
      model0191

end NavierStokes.Nonuniqueness.Exact.November.Strain
