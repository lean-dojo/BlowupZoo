/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries027
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries028
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner043

/-!
# The rows 220 to 223 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `220` to `223` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0220` to `model0223` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner055_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `220` to `223`.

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

/-- The tests of the row `220` of cells pass on the stored numbers of the rows `219`,
`220`, `221`, `222`. -/
theorem model0220 :
    modelTest 220 0 1410 entries0219 entries0220 entries0221 entries0222 = true := by
  cega

/-- The tests of the row `221` of cells pass on the stored numbers of the rows `220`,
`221`, `222`, `223`. -/
theorem model0221 :
    modelTest 221 0 1410 entries0220 entries0221 entries0222 entries0223 = true := by
  cega

/-- The tests of the row `222` of cells pass on the stored numbers of the rows `221`,
`222`, `223`, `224`. -/
theorem model0222 :
    modelTest 222 0 1410 entries0221 entries0222 entries0223 entries0224 = true := by
  cega

/-- The tests of the row `223` of cells pass on the stored numbers of the rows `222`,
`223`, `224`, `225`. -/
theorem model0223 :
    modelTest 223 0 1410 entries0222 entries0223 entries0224 entries0225 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `220 ≤ j ≤ 223`. -/
theorem inner055_spec (j : ℕ) (ha : 220 ≤ j) (hb : j ≤ 223) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0219_eq entries0220_eq entries0221_eq entries0222_eq
      model0220
  · exact modelTest_of (by decide) entries0220_eq entries0221_eq entries0222_eq entries0223_eq
      model0221
  · exact modelTest_of (by decide) entries0221_eq entries0222_eq entries0223_eq entries0224_eq
      model0222
  · exact modelTest_of (by decide) entries0222_eq entries0223_eq entries0224_eq entries0225_eq
      model0223

end NavierStokes.Nonuniqueness.Exact.November.Strain
