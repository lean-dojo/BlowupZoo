/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows30
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 576 to 591 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 480 to 495 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row576` to `supRows_row591` (one example): one row each.
* `supRows_block576` (one example): the rows `576` to `591` together.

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

/-- The node test of the row `j = 576` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row576 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 576 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 577` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row577 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 577 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 578` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row578 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 578 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 579` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row579 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 579 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 580` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row580 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 580 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 581` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row581 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 581 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 582` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row582 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 582 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 583` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row583 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 583 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 584` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row584 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 584 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 585` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row585 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 585 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 586` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row586 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 586 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 587` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row587 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 587 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 588` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row588 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 588 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 589` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row589 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 589 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 590` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row590 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 590 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 591` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row591 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 591 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `576 ≤ j < 592` pass. -/
theorem supRows_block576 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 576 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 2 := rangeAll_append supRows_row576 supRows_row577
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 3 := rangeAll_append h1 supRows_row578
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 4 := rangeAll_append h2 supRows_row579
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 5 := rangeAll_append h3 supRows_row580
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 6 := rangeAll_append h4 supRows_row581
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 7 := rangeAll_append h5 supRows_row582
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 8 := rangeAll_append h6 supRows_row583
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 9 := rangeAll_append h7 supRows_row584
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 10 := rangeAll_append h8 supRows_row585
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 11 := rangeAll_append h9 supRows_row586
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 12 := rangeAll_append h10 supRows_row587
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 13 := rangeAll_append h11 supRows_row588
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 14 := rangeAll_append h12 supRows_row589
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 15 := rangeAll_append h13 supRows_row590
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      576 16 := rangeAll_append h14 supRows_row591
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
