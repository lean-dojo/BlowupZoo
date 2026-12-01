/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries093
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries094
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner176

/-!
# The rows 752 to 755 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `752` to `755` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0752` to `model0755` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner188_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `752` to `755`.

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

/-- The tests of the row `752` of cells pass on the stored numbers of the rows `751`,
`752`, `753`, `754`. -/
theorem model0752 :
    modelTest 752 0 1410 entries0751 entries0752 entries0753 entries0754 = true := by
  cega

/-- The tests of the row `753` of cells pass on the stored numbers of the rows `752`,
`753`, `754`, `755`. -/
theorem model0753 :
    modelTest 753 0 1410 entries0752 entries0753 entries0754 entries0755 = true := by
  cega

/-- The tests of the row `754` of cells pass on the stored numbers of the rows `753`,
`754`, `755`, `756`. -/
theorem model0754 :
    modelTest 754 0 1410 entries0753 entries0754 entries0755 entries0756 = true := by
  cega

/-- The tests of the row `755` of cells pass on the stored numbers of the rows `754`,
`755`, `756`, `757`. -/
theorem model0755 :
    modelTest 755 0 1410 entries0754 entries0755 entries0756 entries0757 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `752 ≤ j ≤ 755`. -/
theorem inner188_spec (j : ℕ) (ha : 752 ≤ j) (hb : j ≤ 755) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0751_eq entries0752_eq entries0753_eq entries0754_eq
      model0752
  · exact modelTest_of (by decide) entries0752_eq entries0753_eq entries0754_eq entries0755_eq
      model0753
  · exact modelTest_of (by decide) entries0753_eq entries0754_eq entries0755_eq entries0756_eq
      model0754
  · exact modelTest_of (by decide) entries0754_eq entries0755_eq entries0756_eq entries0757_eq
      model0755

end NavierStokes.Nonuniqueness.Exact.November.Strain
