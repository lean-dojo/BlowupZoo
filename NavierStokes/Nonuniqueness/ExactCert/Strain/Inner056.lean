/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries027
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries028
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner044

/-!
# The rows 224 to 227 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `224` to `227` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0224` to `model0227` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner056_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `224` to `227`.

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

/-- The tests of the row `224` of cells pass on the stored numbers of the rows `223`,
`224`, `225`, `226`. -/
theorem model0224 :
    modelTest 224 0 1410 entries0223 entries0224 entries0225 entries0226 = true := by
  cega

/-- The tests of the row `225` of cells pass on the stored numbers of the rows `224`,
`225`, `226`, `227`. -/
theorem model0225 :
    modelTest 225 0 1410 entries0224 entries0225 entries0226 entries0227 = true := by
  cega

/-- The tests of the row `226` of cells pass on the stored numbers of the rows `225`,
`226`, `227`, `228`. -/
theorem model0226 :
    modelTest 226 0 1410 entries0225 entries0226 entries0227 entries0228 = true := by
  cega

/-- The tests of the row `227` of cells pass on the stored numbers of the rows `226`,
`227`, `228`, `229`. -/
theorem model0227 :
    modelTest 227 0 1410 entries0226 entries0227 entries0228 entries0229 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `224 ≤ j ≤ 227`. -/
theorem inner056_spec (j : ℕ) (ha : 224 ≤ j) (hb : j ≤ 227) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0223_eq entries0224_eq entries0225_eq entries0226_eq
      model0224
  · exact modelTest_of (by decide) entries0224_eq entries0225_eq entries0226_eq entries0227_eq
      model0225
  · exact modelTest_of (by decide) entries0225_eq entries0226_eq entries0227_eq entries0228_eq
      model0226
  · exact modelTest_of (by decide) entries0226_eq entries0227_eq entries0228_eq entries0229_eq
      model0227

end NavierStokes.Nonuniqueness.Exact.November.Strain
