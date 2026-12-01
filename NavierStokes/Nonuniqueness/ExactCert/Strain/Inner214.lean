/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries106
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries107
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner202

/-!
# The rows 856 to 859 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `856` to `859` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0856` to `model0859` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner214_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `856` to `859`.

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

/-- The tests of the row `856` of cells pass on the stored numbers of the rows `855`,
`856`, `857`, `858`. -/
theorem model0856 :
    modelTest 856 0 1410 entries0855 entries0856 entries0857 entries0858 = true := by
  cega

/-- The tests of the row `857` of cells pass on the stored numbers of the rows `856`,
`857`, `858`, `859`. -/
theorem model0857 :
    modelTest 857 0 1410 entries0856 entries0857 entries0858 entries0859 = true := by
  cega

/-- The tests of the row `858` of cells pass on the stored numbers of the rows `857`,
`858`, `859`, `860`. -/
theorem model0858 :
    modelTest 858 0 1410 entries0857 entries0858 entries0859 entries0860 = true := by
  cega

/-- The tests of the row `859` of cells pass on the stored numbers of the rows `858`,
`859`, `860`, `861`. -/
theorem model0859 :
    modelTest 859 0 1410 entries0858 entries0859 entries0860 entries0861 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `856 ≤ j ≤ 859`. -/
theorem inner214_spec (j : ℕ) (ha : 856 ≤ j) (hb : j ≤ 859) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0855_eq entries0856_eq entries0857_eq entries0858_eq
      model0856
  · exact modelTest_of (by decide) entries0856_eq entries0857_eq entries0858_eq entries0859_eq
      model0857
  · exact modelTest_of (by decide) entries0857_eq entries0858_eq entries0859_eq entries0860_eq
      model0858
  · exact modelTest_of (by decide) entries0858_eq entries0859_eq entries0860_eq entries0861_eq
      model0859

end NavierStokes.Nonuniqueness.Exact.November.Strain
