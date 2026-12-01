/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows28
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 544 to 559 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 448 to 463 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row544` to `supRows_row559` (one example): one row each.
* `supRows_block544` (one example): the rows `544` to `559` together.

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

/-- The node test of the row `j = 544` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row544 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 544 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 545` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row545 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 545 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 546` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row546 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 546 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 547` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row547 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 547 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 548` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row548 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 548 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 549` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row549 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 549 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 550` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row550 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 550 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 551` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row551 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 551 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 552` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row552 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 552 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 553` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row553 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 553 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 554` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row554 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 554 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 555` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row555 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 555 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 556` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row556 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 556 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 557` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row557 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 557 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 558` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row558 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 558 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 559` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row559 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 559 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `544 ≤ j < 560` pass. -/
theorem supRows_block544 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 544 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 2 := rangeAll_append supRows_row544 supRows_row545
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 3 := rangeAll_append h1 supRows_row546
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 4 := rangeAll_append h2 supRows_row547
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 5 := rangeAll_append h3 supRows_row548
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 6 := rangeAll_append h4 supRows_row549
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 7 := rangeAll_append h5 supRows_row550
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 8 := rangeAll_append h6 supRows_row551
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 9 := rangeAll_append h7 supRows_row552
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 10 := rangeAll_append h8 supRows_row553
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 11 := rangeAll_append h9 supRows_row554
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 12 := rangeAll_append h10 supRows_row555
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 13 := rangeAll_append h11 supRows_row556
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 14 := rangeAll_append h12 supRows_row557
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 15 := rangeAll_append h13 supRows_row558
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      544 16 := rangeAll_append h14 supRows_row559
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
