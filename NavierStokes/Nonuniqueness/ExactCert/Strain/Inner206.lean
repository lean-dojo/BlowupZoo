/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries102
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries103
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner194

/-!
# The rows 824 to 827 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `824` to `827` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0824` to `model0827` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner206_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `824` to `827`.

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

/-- The tests of the row `824` of cells pass on the stored numbers of the rows `823`,
`824`, `825`, `826`. -/
theorem model0824 :
    modelTest 824 0 1410 entries0823 entries0824 entries0825 entries0826 = true := by
  cega

/-- The tests of the row `825` of cells pass on the stored numbers of the rows `824`,
`825`, `826`, `827`. -/
theorem model0825 :
    modelTest 825 0 1410 entries0824 entries0825 entries0826 entries0827 = true := by
  cega

/-- The tests of the row `826` of cells pass on the stored numbers of the rows `825`,
`826`, `827`, `828`. -/
theorem model0826 :
    modelTest 826 0 1410 entries0825 entries0826 entries0827 entries0828 = true := by
  cega

/-- The tests of the row `827` of cells pass on the stored numbers of the rows `826`,
`827`, `828`, `829`. -/
theorem model0827 :
    modelTest 827 0 1410 entries0826 entries0827 entries0828 entries0829 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `824 ≤ j ≤ 827`. -/
theorem inner206_spec (j : ℕ) (ha : 824 ≤ j) (hb : j ≤ 827) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0823_eq entries0824_eq entries0825_eq entries0826_eq
      model0824
  · exact modelTest_of (by decide) entries0824_eq entries0825_eq entries0826_eq entries0827_eq
      model0825
  · exact modelTest_of (by decide) entries0825_eq entries0826_eq entries0827_eq entries0828_eq
      model0826
  · exact modelTest_of (by decide) entries0826_eq entries0827_eq entries0828_eq entries0829_eq
      model0827

end NavierStokes.Nonuniqueness.Exact.November.Strain
