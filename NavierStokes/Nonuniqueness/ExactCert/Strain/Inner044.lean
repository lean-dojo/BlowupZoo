/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries021
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries022
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner032

/-!
# The rows 176 to 179 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `176` to `179` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0176` to `model0179` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner044_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `176` to `179`.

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

/-- The tests of the row `176` of cells pass on the stored numbers of the rows `175`,
`176`, `177`, `178`. -/
theorem model0176 :
    modelTest 176 0 1410 entries0175 entries0176 entries0177 entries0178 = true := by
  cega

/-- The tests of the row `177` of cells pass on the stored numbers of the rows `176`,
`177`, `178`, `179`. -/
theorem model0177 :
    modelTest 177 0 1410 entries0176 entries0177 entries0178 entries0179 = true := by
  cega

/-- The tests of the row `178` of cells pass on the stored numbers of the rows `177`,
`178`, `179`, `180`. -/
theorem model0178 :
    modelTest 178 0 1410 entries0177 entries0178 entries0179 entries0180 = true := by
  cega

/-- The tests of the row `179` of cells pass on the stored numbers of the rows `178`,
`179`, `180`, `181`. -/
theorem model0179 :
    modelTest 179 0 1410 entries0178 entries0179 entries0180 entries0181 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `176 ≤ j ≤ 179`. -/
theorem inner044_spec (j : ℕ) (ha : 176 ≤ j) (hb : j ≤ 179) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0175_eq entries0176_eq entries0177_eq entries0178_eq
      model0176
  · exact modelTest_of (by decide) entries0176_eq entries0177_eq entries0178_eq entries0179_eq
      model0177
  · exact modelTest_of (by decide) entries0177_eq entries0178_eq entries0179_eq entries0180_eq
      model0178
  · exact modelTest_of (by decide) entries0178_eq entries0179_eq entries0180_eq entries0181_eq
      model0179

end NavierStokes.Nonuniqueness.Exact.November.Strain
