/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries008
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries009
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner005

/-!
# The rows 68 to 71 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `68` to `71` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0068` to `model0071` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner017_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `68` to `71`.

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

/-- The tests of the row `68` of cells pass on the stored numbers of the rows `67`,
`68`, `69`, `70`. -/
theorem model0068 :
    modelTest 68 0 1410 entries0067 entries0068 entries0069 entries0070 = true := by
  cega

/-- The tests of the row `69` of cells pass on the stored numbers of the rows `68`,
`69`, `70`, `71`. -/
theorem model0069 :
    modelTest 69 0 1410 entries0068 entries0069 entries0070 entries0071 = true := by
  cega

/-- The tests of the row `70` of cells pass on the stored numbers of the rows `69`,
`70`, `71`, `72`. -/
theorem model0070 :
    modelTest 70 0 1410 entries0069 entries0070 entries0071 entries0072 = true := by
  cega

/-- The tests of the row `71` of cells pass on the stored numbers of the rows `70`,
`71`, `72`, `73`. -/
theorem model0071 :
    modelTest 71 0 1410 entries0070 entries0071 entries0072 entries0073 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `68 ≤ j ≤ 71`. -/
theorem inner017_spec (j : ℕ) (ha : 68 ≤ j) (hb : j ≤ 71) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0067_eq entries0068_eq entries0069_eq entries0070_eq
      model0068
  · exact modelTest_of (by decide) entries0068_eq entries0069_eq entries0070_eq entries0071_eq
      model0069
  · exact modelTest_of (by decide) entries0069_eq entries0070_eq entries0071_eq entries0072_eq
      model0070
  · exact modelTest_of (by decide) entries0070_eq entries0071_eq entries0072_eq entries0073_eq
      model0071

end NavierStokes.Nonuniqueness.Exact.November.Strain
