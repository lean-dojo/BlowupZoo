/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows83
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1424 to 1439 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1328 to 1343 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1424` to `supRows_row1439` (one example): one row each.
* `supRows_block1424` (one example): the rows `1424` to `1439` together.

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

/-- The node test of the row `j = 1424` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1424 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1424 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1425` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1425 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1425 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1426` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1426 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1426 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1427` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1427 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1427 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1428` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1428 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1428 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1429` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1429 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1429 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1430` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1430 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1430 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1431` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1431 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1431 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1432` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1432 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1432 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1433` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1433 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1433 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1434` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1434 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1434 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1435` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1435 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1435 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1436` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1436 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1436 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1437` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1437 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1437 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1438` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1438 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1438 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1439` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1439 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1439 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1424 ≤ j < 1440` pass. -/
theorem supRows_block1424 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1424 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 2 := rangeAll_append supRows_row1424 supRows_row1425
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 3 := rangeAll_append h1 supRows_row1426
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 4 := rangeAll_append h2 supRows_row1427
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 5 := rangeAll_append h3 supRows_row1428
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 6 := rangeAll_append h4 supRows_row1429
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 7 := rangeAll_append h5 supRows_row1430
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 8 := rangeAll_append h6 supRows_row1431
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 9 := rangeAll_append h7 supRows_row1432
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 10 := rangeAll_append h8 supRows_row1433
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 11 := rangeAll_append h9 supRows_row1434
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 12 := rangeAll_append h10 supRows_row1435
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 13 := rangeAll_append h11 supRows_row1436
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 14 := rangeAll_append h12 supRows_row1437
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 15 := rangeAll_append h13 supRows_row1438
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1424 16 := rangeAll_append h14 supRows_row1439
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
