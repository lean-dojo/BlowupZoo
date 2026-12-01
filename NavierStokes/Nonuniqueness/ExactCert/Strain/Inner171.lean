/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries085
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries086
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner159

/-!
# The rows 684 to 687 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `684` to `687` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0684` to `model0687` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner171_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `684` to `687`.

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

/-- The tests of the row `684` of cells pass on the stored numbers of the rows `683`,
`684`, `685`, `686`. -/
theorem model0684 :
    modelTest 684 0 1410 entries0683 entries0684 entries0685 entries0686 = true := by
  cega

/-- The tests of the row `685` of cells pass on the stored numbers of the rows `684`,
`685`, `686`, `687`. -/
theorem model0685 :
    modelTest 685 0 1410 entries0684 entries0685 entries0686 entries0687 = true := by
  cega

/-- The tests of the row `686` of cells pass on the stored numbers of the rows `685`,
`686`, `687`, `688`. -/
theorem model0686 :
    modelTest 686 0 1410 entries0685 entries0686 entries0687 entries0688 = true := by
  cega

/-- The tests of the row `687` of cells pass on the stored numbers of the rows `686`,
`687`, `688`, `689`. -/
theorem model0687 :
    modelTest 687 0 1410 entries0686 entries0687 entries0688 entries0689 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `684 ≤ j ≤ 687`. -/
theorem inner171_spec (j : ℕ) (ha : 684 ≤ j) (hb : j ≤ 687) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0683_eq entries0684_eq entries0685_eq entries0686_eq
      model0684
  · exact modelTest_of (by decide) entries0684_eq entries0685_eq entries0686_eq entries0687_eq
      model0685
  · exact modelTest_of (by decide) entries0685_eq entries0686_eq entries0687_eq entries0688_eq
      model0686
  · exact modelTest_of (by decide) entries0686_eq entries0687_eq entries0688_eq entries0689_eq
      model0687

end NavierStokes.Nonuniqueness.Exact.November.Strain
