/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries070
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries071
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner129

/-!
# The rows 564 to 567 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `564` to `567` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0564` to `model0567` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner141_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `564` to `567`.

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

/-- The tests of the row `564` of cells pass on the stored numbers of the rows `563`,
`564`, `565`, `566`. -/
theorem model0564 :
    modelTest 564 0 1410 entries0563 entries0564 entries0565 entries0566 = true := by
  cega

/-- The tests of the row `565` of cells pass on the stored numbers of the rows `564`,
`565`, `566`, `567`. -/
theorem model0565 :
    modelTest 565 0 1410 entries0564 entries0565 entries0566 entries0567 = true := by
  cega

/-- The tests of the row `566` of cells pass on the stored numbers of the rows `565`,
`566`, `567`, `568`. -/
theorem model0566 :
    modelTest 566 0 1410 entries0565 entries0566 entries0567 entries0568 = true := by
  cega

/-- The tests of the row `567` of cells pass on the stored numbers of the rows `566`,
`567`, `568`, `569`. -/
theorem model0567 :
    modelTest 567 0 1410 entries0566 entries0567 entries0568 entries0569 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `564 ≤ j ≤ 567`. -/
theorem inner141_spec (j : ℕ) (ha : 564 ≤ j) (hb : j ≤ 567) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0563_eq entries0564_eq entries0565_eq entries0566_eq
      model0564
  · exact modelTest_of (by decide) entries0564_eq entries0565_eq entries0566_eq entries0567_eq
      model0565
  · exact modelTest_of (by decide) entries0565_eq entries0566_eq entries0567_eq entries0568_eq
      model0566
  · exact modelTest_of (by decide) entries0566_eq entries0567_eq entries0568_eq entries0569_eq
      model0567

end NavierStokes.Nonuniqueness.Exact.November.Strain
