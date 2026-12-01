/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows86
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1472 to 1487 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1376 to 1391 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1472` to `supRows_row1487` (one example): one row each.
* `supRows_block1472` (one example): the rows `1472` to `1487` together.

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

/-- The node test of the row `j = 1472` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1472 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1472 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1473` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1473 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1473 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1474` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1474 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1474 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1475` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1475 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1475 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1476` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1476 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1476 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1477` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1477 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1477 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1478` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1478 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1478 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1479` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1479 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1479 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1480` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1480 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1480 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1481` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1481 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1481 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1482` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1482 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1482 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1483` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1483 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1483 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1484` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1484 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1484 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1485` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1485 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1485 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1486` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1486 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1486 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1487` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1487 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1487 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1472 ≤ j < 1488` pass. -/
theorem supRows_block1472 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1472 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 2 := rangeAll_append supRows_row1472 supRows_row1473
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 3 := rangeAll_append h1 supRows_row1474
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 4 := rangeAll_append h2 supRows_row1475
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 5 := rangeAll_append h3 supRows_row1476
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 6 := rangeAll_append h4 supRows_row1477
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 7 := rangeAll_append h5 supRows_row1478
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 8 := rangeAll_append h6 supRows_row1479
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 9 := rangeAll_append h7 supRows_row1480
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 10 := rangeAll_append h8 supRows_row1481
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 11 := rangeAll_append h9 supRows_row1482
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 12 := rangeAll_append h10 supRows_row1483
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 13 := rangeAll_append h11 supRows_row1484
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 14 := rangeAll_append h12 supRows_row1485
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 15 := rangeAll_append h13 supRows_row1486
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1472 16 := rangeAll_append h14 supRows_row1487
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
