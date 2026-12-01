/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows84
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1440 to 1455 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1344 to 1359 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1440` to `supRows_row1455` (one example): one row each.
* `supRows_block1440` (one example): the rows `1440` to `1455` together.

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

/-- The node test of the row `j = 1440` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1440 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1440 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1441` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1441 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1441 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1442` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1442 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1442 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1443` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1443 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1443 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1444` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1444 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1444 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1445` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1445 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1445 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1446` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1446 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1446 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1447` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1447 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1447 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1448` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1448 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1448 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1449` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1449 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1449 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1450` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1450 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1450 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1451` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1451 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1451 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1452` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1452 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1452 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1453` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1453 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1453 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1454` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1454 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1454 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1455` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1455 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1455 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1440 ≤ j < 1456` pass. -/
theorem supRows_block1440 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1440 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 2 := rangeAll_append supRows_row1440 supRows_row1441
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 3 := rangeAll_append h1 supRows_row1442
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 4 := rangeAll_append h2 supRows_row1443
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 5 := rangeAll_append h3 supRows_row1444
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 6 := rangeAll_append h4 supRows_row1445
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 7 := rangeAll_append h5 supRows_row1446
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 8 := rangeAll_append h6 supRows_row1447
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 9 := rangeAll_append h7 supRows_row1448
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 10 := rangeAll_append h8 supRows_row1449
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 11 := rangeAll_append h9 supRows_row1450
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 12 := rangeAll_append h10 supRows_row1451
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 13 := rangeAll_append h11 supRows_row1452
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 14 := rangeAll_append h12 supRows_row1453
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 15 := rangeAll_append h13 supRows_row1454
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1440 16 := rangeAll_append h14 supRows_row1455
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
