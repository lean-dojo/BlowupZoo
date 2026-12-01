/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries023
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries024
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner036

/-!
# The rows 192 to 195 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `192` to `195` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0192` to `model0195` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner048_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `192` to `195`.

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

/-- The tests of the row `192` of cells pass on the stored numbers of the rows `191`,
`192`, `193`, `194`. -/
theorem model0192 :
    modelTest 192 0 1410 entries0191 entries0192 entries0193 entries0194 = true := by
  cega

/-- The tests of the row `193` of cells pass on the stored numbers of the rows `192`,
`193`, `194`, `195`. -/
theorem model0193 :
    modelTest 193 0 1410 entries0192 entries0193 entries0194 entries0195 = true := by
  cega

/-- The tests of the row `194` of cells pass on the stored numbers of the rows `193`,
`194`, `195`, `196`. -/
theorem model0194 :
    modelTest 194 0 1410 entries0193 entries0194 entries0195 entries0196 = true := by
  cega

/-- The tests of the row `195` of cells pass on the stored numbers of the rows `194`,
`195`, `196`, `197`. -/
theorem model0195 :
    modelTest 195 0 1410 entries0194 entries0195 entries0196 entries0197 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `192 ≤ j ≤ 195`. -/
theorem inner048_spec (j : ℕ) (ha : 192 ≤ j) (hb : j ≤ 195) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0191_eq entries0192_eq entries0193_eq entries0194_eq
      model0192
  · exact modelTest_of (by decide) entries0192_eq entries0193_eq entries0194_eq entries0195_eq
      model0193
  · exact modelTest_of (by decide) entries0193_eq entries0194_eq entries0195_eq entries0196_eq
      model0194
  · exact modelTest_of (by decide) entries0194_eq entries0195_eq entries0196_eq entries0197_eq
      model0195

end NavierStokes.Nonuniqueness.Exact.November.Strain
