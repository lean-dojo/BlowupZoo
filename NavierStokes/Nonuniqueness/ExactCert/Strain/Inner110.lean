/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries054
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries055
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner098

/-!
# The rows 440 to 443 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `440` to `443` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0440` to `model0443` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner110_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `440` to `443`.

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

/-- The tests of the row `440` of cells pass on the stored numbers of the rows `439`,
`440`, `441`, `442`. -/
theorem model0440 :
    modelTest 440 0 1410 entries0439 entries0440 entries0441 entries0442 = true := by
  cega

/-- The tests of the row `441` of cells pass on the stored numbers of the rows `440`,
`441`, `442`, `443`. -/
theorem model0441 :
    modelTest 441 0 1410 entries0440 entries0441 entries0442 entries0443 = true := by
  cega

/-- The tests of the row `442` of cells pass on the stored numbers of the rows `441`,
`442`, `443`, `444`. -/
theorem model0442 :
    modelTest 442 0 1410 entries0441 entries0442 entries0443 entries0444 = true := by
  cega

/-- The tests of the row `443` of cells pass on the stored numbers of the rows `442`,
`443`, `444`, `445`. -/
theorem model0443 :
    modelTest 443 0 1410 entries0442 entries0443 entries0444 entries0445 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `440 ≤ j ≤ 443`. -/
theorem inner110_spec (j : ℕ) (ha : 440 ≤ j) (hb : j ≤ 443) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0439_eq entries0440_eq entries0441_eq entries0442_eq
      model0440
  · exact modelTest_of (by decide) entries0440_eq entries0441_eq entries0442_eq entries0443_eq
      model0441
  · exact modelTest_of (by decide) entries0441_eq entries0442_eq entries0443_eq entries0444_eq
      model0442
  · exact modelTest_of (by decide) entries0442_eq entries0443_eq entries0444_eq entries0445_eq
      model0443

end NavierStokes.Nonuniqueness.Exact.November.Strain
