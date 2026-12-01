/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries047
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries048
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner084

/-!
# The rows 384 to 387 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `384` to `387` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0384` to `model0387` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner096_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `384` to `387`.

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

/-- The tests of the row `384` of cells pass on the stored numbers of the rows `383`,
`384`, `385`, `386`. -/
theorem model0384 :
    modelTest 384 0 1410 entries0383 entries0384 entries0385 entries0386 = true := by
  cega

/-- The tests of the row `385` of cells pass on the stored numbers of the rows `384`,
`385`, `386`, `387`. -/
theorem model0385 :
    modelTest 385 0 1410 entries0384 entries0385 entries0386 entries0387 = true := by
  cega

/-- The tests of the row `386` of cells pass on the stored numbers of the rows `385`,
`386`, `387`, `388`. -/
theorem model0386 :
    modelTest 386 0 1410 entries0385 entries0386 entries0387 entries0388 = true := by
  cega

/-- The tests of the row `387` of cells pass on the stored numbers of the rows `386`,
`387`, `388`, `389`. -/
theorem model0387 :
    modelTest 387 0 1410 entries0386 entries0387 entries0388 entries0389 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `384 ≤ j ≤ 387`. -/
theorem inner096_spec (j : ℕ) (ha : 384 ≤ j) (hb : j ≤ 387) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0383_eq entries0384_eq entries0385_eq entries0386_eq
      model0384
  · exact modelTest_of (by decide) entries0384_eq entries0385_eq entries0386_eq entries0387_eq
      model0385
  · exact modelTest_of (by decide) entries0385_eq entries0386_eq entries0387_eq entries0388_eq
      model0386
  · exact modelTest_of (by decide) entries0386_eq entries0387_eq entries0388_eq entries0389_eq
      model0387

end NavierStokes.Nonuniqueness.Exact.November.Strain
