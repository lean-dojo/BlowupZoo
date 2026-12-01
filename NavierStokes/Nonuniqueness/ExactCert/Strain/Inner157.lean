/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries078
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries079
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner145

/-!
# The rows 628 to 631 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `628` to `631` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0628` to `model0631` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner157_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `628` to `631`.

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

/-- The tests of the row `628` of cells pass on the stored numbers of the rows `627`,
`628`, `629`, `630`. -/
theorem model0628 :
    modelTest 628 0 1410 entries0627 entries0628 entries0629 entries0630 = true := by
  cega

/-- The tests of the row `629` of cells pass on the stored numbers of the rows `628`,
`629`, `630`, `631`. -/
theorem model0629 :
    modelTest 629 0 1410 entries0628 entries0629 entries0630 entries0631 = true := by
  cega

/-- The tests of the row `630` of cells pass on the stored numbers of the rows `629`,
`630`, `631`, `632`. -/
theorem model0630 :
    modelTest 630 0 1410 entries0629 entries0630 entries0631 entries0632 = true := by
  cega

/-- The tests of the row `631` of cells pass on the stored numbers of the rows `630`,
`631`, `632`, `633`. -/
theorem model0631 :
    modelTest 631 0 1410 entries0630 entries0631 entries0632 entries0633 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `628 ≤ j ≤ 631`. -/
theorem inner157_spec (j : ℕ) (ha : 628 ≤ j) (hb : j ≤ 631) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0627_eq entries0628_eq entries0629_eq entries0630_eq
      model0628
  · exact modelTest_of (by decide) entries0628_eq entries0629_eq entries0630_eq entries0631_eq
      model0629
  · exact modelTest_of (by decide) entries0629_eq entries0630_eq entries0631_eq entries0632_eq
      model0630
  · exact modelTest_of (by decide) entries0630_eq entries0631_eq entries0632_eq entries0633_eq
      model0631

end NavierStokes.Nonuniqueness.Exact.November.Strain
