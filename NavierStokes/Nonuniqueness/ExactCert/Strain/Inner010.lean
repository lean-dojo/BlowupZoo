/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries004
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries005
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes

/-!
# The rows 40 to 43 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `40` to `43` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `model0040` to `model0043` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner010_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `40` to `43`.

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

/-- The tests of the row `40` of cells pass on the stored numbers of the rows `39`,
`40`, `41`, `42`. -/
theorem model0040 :
    modelTest 40 0 1410 entries0039 entries0040 entries0041 entries0042 = true := by
  cega

/-- The tests of the row `41` of cells pass on the stored numbers of the rows `40`,
`41`, `42`, `43`. -/
theorem model0041 :
    modelTest 41 0 1410 entries0040 entries0041 entries0042 entries0043 = true := by
  cega

/-- The tests of the row `42` of cells pass on the stored numbers of the rows `41`,
`42`, `43`, `44`. -/
theorem model0042 :
    modelTest 42 0 1410 entries0041 entries0042 entries0043 entries0044 = true := by
  cega

/-- The tests of the row `43` of cells pass on the stored numbers of the rows `42`,
`43`, `44`, `45`. -/
theorem model0043 :
    modelTest 43 0 1410 entries0042 entries0043 entries0044 entries0045 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `40 ≤ j ≤ 43`. -/
theorem inner010_spec (j : ℕ) (ha : 40 ≤ j) (hb : j ≤ 43) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0039_eq entries0040_eq entries0041_eq entries0042_eq
      model0040
  · exact modelTest_of (by decide) entries0040_eq entries0041_eq entries0042_eq entries0043_eq
      model0041
  · exact modelTest_of (by decide) entries0041_eq entries0042_eq entries0043_eq entries0044_eq
      model0042
  · exact modelTest_of (by decide) entries0042_eq entries0043_eq entries0044_eq entries0045_eq
      model0043

end NavierStokes.Nonuniqueness.Exact.November.Strain
