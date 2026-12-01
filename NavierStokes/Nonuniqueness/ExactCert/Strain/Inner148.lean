/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries073
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries074
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner136

/-!
# The rows 592 to 595 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `592` to `595` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0592` to `model0595` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner148_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `592` to `595`.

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

/-- The tests of the row `592` of cells pass on the stored numbers of the rows `591`,
`592`, `593`, `594`. -/
theorem model0592 :
    modelTest 592 0 1410 entries0591 entries0592 entries0593 entries0594 = true := by
  cega

/-- The tests of the row `593` of cells pass on the stored numbers of the rows `592`,
`593`, `594`, `595`. -/
theorem model0593 :
    modelTest 593 0 1410 entries0592 entries0593 entries0594 entries0595 = true := by
  cega

/-- The tests of the row `594` of cells pass on the stored numbers of the rows `593`,
`594`, `595`, `596`. -/
theorem model0594 :
    modelTest 594 0 1410 entries0593 entries0594 entries0595 entries0596 = true := by
  cega

/-- The tests of the row `595` of cells pass on the stored numbers of the rows `594`,
`595`, `596`, `597`. -/
theorem model0595 :
    modelTest 595 0 1410 entries0594 entries0595 entries0596 entries0597 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `592 ≤ j ≤ 595`. -/
theorem inner148_spec (j : ℕ) (ha : 592 ≤ j) (hb : j ≤ 595) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0591_eq entries0592_eq entries0593_eq entries0594_eq
      model0592
  · exact modelTest_of (by decide) entries0592_eq entries0593_eq entries0594_eq entries0595_eq
      model0593
  · exact modelTest_of (by decide) entries0593_eq entries0594_eq entries0595_eq entries0596_eq
      model0594
  · exact modelTest_of (by decide) entries0594_eq entries0595_eq entries0596_eq entries0597_eq
      model0595

end NavierStokes.Nonuniqueness.Exact.November.Strain
