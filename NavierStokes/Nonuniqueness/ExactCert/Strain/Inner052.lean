/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries025
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries026
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner040

/-!
# The rows 208 to 211 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `208` to `211` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0208` to `model0211` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner052_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `208` to `211`.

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

/-- The tests of the row `208` of cells pass on the stored numbers of the rows `207`,
`208`, `209`, `210`. -/
theorem model0208 :
    modelTest 208 0 1410 entries0207 entries0208 entries0209 entries0210 = true := by
  cega

/-- The tests of the row `209` of cells pass on the stored numbers of the rows `208`,
`209`, `210`, `211`. -/
theorem model0209 :
    modelTest 209 0 1410 entries0208 entries0209 entries0210 entries0211 = true := by
  cega

/-- The tests of the row `210` of cells pass on the stored numbers of the rows `209`,
`210`, `211`, `212`. -/
theorem model0210 :
    modelTest 210 0 1410 entries0209 entries0210 entries0211 entries0212 = true := by
  cega

/-- The tests of the row `211` of cells pass on the stored numbers of the rows `210`,
`211`, `212`, `213`. -/
theorem model0211 :
    modelTest 211 0 1410 entries0210 entries0211 entries0212 entries0213 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `208 ≤ j ≤ 211`. -/
theorem inner052_spec (j : ℕ) (ha : 208 ≤ j) (hb : j ≤ 211) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0207_eq entries0208_eq entries0209_eq entries0210_eq
      model0208
  · exact modelTest_of (by decide) entries0208_eq entries0209_eq entries0210_eq entries0211_eq
      model0209
  · exact modelTest_of (by decide) entries0209_eq entries0210_eq entries0211_eq entries0212_eq
      model0210
  · exact modelTest_of (by decide) entries0210_eq entries0211_eq entries0212_eq entries0213_eq
      model0211

end NavierStokes.Nonuniqueness.Exact.November.Strain
