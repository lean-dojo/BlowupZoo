/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries088
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries089
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner165

/-!
# The rows 708 to 711 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `708` to `711` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0708` to `model0711` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner177_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `708` to `711`.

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

/-- The tests of the row `708` of cells pass on the stored numbers of the rows `707`,
`708`, `709`, `710`. -/
theorem model0708 :
    modelTest 708 0 1410 entries0707 entries0708 entries0709 entries0710 = true := by
  cega

/-- The tests of the row `709` of cells pass on the stored numbers of the rows `708`,
`709`, `710`, `711`. -/
theorem model0709 :
    modelTest 709 0 1410 entries0708 entries0709 entries0710 entries0711 = true := by
  cega

/-- The tests of the row `710` of cells pass on the stored numbers of the rows `709`,
`710`, `711`, `712`. -/
theorem model0710 :
    modelTest 710 0 1410 entries0709 entries0710 entries0711 entries0712 = true := by
  cega

/-- The tests of the row `711` of cells pass on the stored numbers of the rows `710`,
`711`, `712`, `713`. -/
theorem model0711 :
    modelTest 711 0 1410 entries0710 entries0711 entries0712 entries0713 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `708 ≤ j ≤ 711`. -/
theorem inner177_spec (j : ℕ) (ha : 708 ≤ j) (hb : j ≤ 711) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0707_eq entries0708_eq entries0709_eq entries0710_eq
      model0708
  · exact modelTest_of (by decide) entries0708_eq entries0709_eq entries0710_eq entries0711_eq
      model0709
  · exact modelTest_of (by decide) entries0709_eq entries0710_eq entries0711_eq entries0712_eq
      model0710
  · exact modelTest_of (by decide) entries0710_eq entries0711_eq entries0712_eq entries0713_eq
      model0711

end NavierStokes.Nonuniqueness.Exact.November.Strain
