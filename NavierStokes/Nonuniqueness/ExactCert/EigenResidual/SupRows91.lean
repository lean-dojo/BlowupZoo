/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows85
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1456 to 1471 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1360 to 1375 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1456` to `supRows_row1471` (one example): one row each.
* `supRows_block1456` (one example): the rows `1456` to `1471` together.

## Relations

The test is `supRowCheckAt` of `EigenResidual.SupProgram`. The row checks of (4.66) have the same
form of modules (`Rows*`). `EigenResidual.SupRows` joins the blocks, and `EigenResidual.SupNode`
says what a passing test gives.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The node test of the row `j = 1456` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1456 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1456 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1457` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1457 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1457 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1458` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1458 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1458 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1459` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1459 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1459 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1460` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1460 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1460 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1461` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1461 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1461 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1462` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1462 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1462 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1463` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1463 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1463 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1464` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1464 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1464 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1465` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1465 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1465 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1466` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1466 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1466 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1467` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1467 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1467 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1468` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1468 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1468 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1469` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1469 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1469 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1470` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1470 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1470 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1471` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1471 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1471 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1456 ≤ j < 1472` pass. -/
theorem supRows_block1456 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1456 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 2 := rangeAll_append supRows_row1456 supRows_row1457
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 3 := rangeAll_append h1 supRows_row1458
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 4 := rangeAll_append h2 supRows_row1459
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 5 := rangeAll_append h3 supRows_row1460
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 6 := rangeAll_append h4 supRows_row1461
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 7 := rangeAll_append h5 supRows_row1462
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 8 := rangeAll_append h6 supRows_row1463
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 9 := rangeAll_append h7 supRows_row1464
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 10 := rangeAll_append h8 supRows_row1465
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 11 := rangeAll_append h9 supRows_row1466
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 12 := rangeAll_append h10 supRows_row1467
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 13 := rangeAll_append h11 supRows_row1468
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 14 := rangeAll_append h12 supRows_row1469
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 15 := rangeAll_append h13 supRows_row1470
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1456 16 := rangeAll_append h14 supRows_row1471
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
