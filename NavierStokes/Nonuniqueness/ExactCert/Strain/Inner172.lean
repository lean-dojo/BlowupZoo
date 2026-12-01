/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries085
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries086
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner160

/-!
# The rows 688 to 691 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `688` to `691` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0688` to `model0691` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner172_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `688` to `691`.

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

/-- The tests of the row `688` of cells pass on the stored numbers of the rows `687`,
`688`, `689`, `690`. -/
theorem model0688 :
    modelTest 688 0 1410 entries0687 entries0688 entries0689 entries0690 = true := by
  cega

/-- The tests of the row `689` of cells pass on the stored numbers of the rows `688`,
`689`, `690`, `691`. -/
theorem model0689 :
    modelTest 689 0 1410 entries0688 entries0689 entries0690 entries0691 = true := by
  cega

/-- The tests of the row `690` of cells pass on the stored numbers of the rows `689`,
`690`, `691`, `692`. -/
theorem model0690 :
    modelTest 690 0 1410 entries0689 entries0690 entries0691 entries0692 = true := by
  cega

/-- The tests of the row `691` of cells pass on the stored numbers of the rows `690`,
`691`, `692`, `693`. -/
theorem model0691 :
    modelTest 691 0 1410 entries0690 entries0691 entries0692 entries0693 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `688 ≤ j ≤ 691`. -/
theorem inner172_spec (j : ℕ) (ha : 688 ≤ j) (hb : j ≤ 691) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0687_eq entries0688_eq entries0689_eq entries0690_eq
      model0688
  · exact modelTest_of (by decide) entries0688_eq entries0689_eq entries0690_eq entries0691_eq
      model0689
  · exact modelTest_of (by decide) entries0689_eq entries0690_eq entries0691_eq entries0692_eq
      model0690
  · exact modelTest_of (by decide) entries0690_eq entries0691_eq entries0692_eq entries0693_eq
      model0691

end NavierStokes.Nonuniqueness.Exact.November.Strain
