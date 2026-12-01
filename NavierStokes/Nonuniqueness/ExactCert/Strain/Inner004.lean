/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries001
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries002
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes

/-!
# The rows 16 to 19 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `16` to `19` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `model0016` to `model0019` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner004_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `16` to `19`.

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

/-- The tests of the row `16` of cells pass on the stored numbers of the rows `15`,
`16`, `17`, `18`. -/
theorem model0016 :
    modelTest 16 0 1410 entries0015 entries0016 entries0017 entries0018 = true := by
  cega

/-- The tests of the row `17` of cells pass on the stored numbers of the rows `16`,
`17`, `18`, `19`. -/
theorem model0017 :
    modelTest 17 0 1410 entries0016 entries0017 entries0018 entries0019 = true := by
  cega

/-- The tests of the row `18` of cells pass on the stored numbers of the rows `17`,
`18`, `19`, `20`. -/
theorem model0018 :
    modelTest 18 0 1410 entries0017 entries0018 entries0019 entries0020 = true := by
  cega

/-- The tests of the row `19` of cells pass on the stored numbers of the rows `18`,
`19`, `20`, `21`. -/
theorem model0019 :
    modelTest 19 0 1410 entries0018 entries0019 entries0020 entries0021 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `16 ≤ j ≤ 19`. -/
theorem inner004_spec (j : ℕ) (ha : 16 ≤ j) (hb : j ≤ 19) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0015_eq entries0016_eq entries0017_eq entries0018_eq
      model0016
  · exact modelTest_of (by decide) entries0016_eq entries0017_eq entries0018_eq entries0019_eq
      model0017
  · exact modelTest_of (by decide) entries0017_eq entries0018_eq entries0019_eq entries0020_eq
      model0018
  · exact modelTest_of (by decide) entries0018_eq entries0019_eq entries0020_eq entries0021_eq
      model0019

end NavierStokes.Nonuniqueness.Exact.November.Strain
