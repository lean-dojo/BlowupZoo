/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries016
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries017
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner021

/-!
# The rows 132 to 135 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `132` to `135` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0132` to `model0135` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner033_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `132` to `135`.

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

/-- The tests of the row `132` of cells pass on the stored numbers of the rows `131`,
`132`, `133`, `134`. -/
theorem model0132 :
    modelTest 132 0 1410 entries0131 entries0132 entries0133 entries0134 = true := by
  cega

/-- The tests of the row `133` of cells pass on the stored numbers of the rows `132`,
`133`, `134`, `135`. -/
theorem model0133 :
    modelTest 133 0 1410 entries0132 entries0133 entries0134 entries0135 = true := by
  cega

/-- The tests of the row `134` of cells pass on the stored numbers of the rows `133`,
`134`, `135`, `136`. -/
theorem model0134 :
    modelTest 134 0 1410 entries0133 entries0134 entries0135 entries0136 = true := by
  cega

/-- The tests of the row `135` of cells pass on the stored numbers of the rows `134`,
`135`, `136`, `137`. -/
theorem model0135 :
    modelTest 135 0 1410 entries0134 entries0135 entries0136 entries0137 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `132 ≤ j ≤ 135`. -/
theorem inner033_spec (j : ℕ) (ha : 132 ≤ j) (hb : j ≤ 135) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0131_eq entries0132_eq entries0133_eq entries0134_eq
      model0132
  · exact modelTest_of (by decide) entries0132_eq entries0133_eq entries0134_eq entries0135_eq
      model0133
  · exact modelTest_of (by decide) entries0133_eq entries0134_eq entries0135_eq entries0136_eq
      model0134
  · exact modelTest_of (by decide) entries0134_eq entries0135_eq entries0136_eq entries0137_eq
      model0135

end NavierStokes.Nonuniqueness.Exact.November.Strain
