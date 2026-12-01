/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows24
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 480 to 495 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 384 to 399 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row480` to `supRows_row495` (one example): one row each.
* `supRows_block480` (one example): the rows `480` to `495` together.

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

/-- The node test of the row `j = 480` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row480 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 480 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 481` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row481 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 481 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 482` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row482 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 482 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 483` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row483 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 483 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 484` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row484 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 484 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 485` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row485 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 485 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 486` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row486 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 486 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 487` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row487 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 487 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 488` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row488 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 488 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 489` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row489 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 489 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 490` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row490 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 490 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 491` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row491 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 491 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 492` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row492 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 492 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 493` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row493 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 493 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 494` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row494 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 494 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 495` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row495 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 495 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `480 ≤ j < 496` pass. -/
theorem supRows_block480 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 480 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 2 := rangeAll_append supRows_row480 supRows_row481
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 3 := rangeAll_append h1 supRows_row482
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 4 := rangeAll_append h2 supRows_row483
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 5 := rangeAll_append h3 supRows_row484
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 6 := rangeAll_append h4 supRows_row485
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 7 := rangeAll_append h5 supRows_row486
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 8 := rangeAll_append h6 supRows_row487
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 9 := rangeAll_append h7 supRows_row488
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 10 := rangeAll_append h8 supRows_row489
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 11 := rangeAll_append h9 supRows_row490
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 12 := rangeAll_append h10 supRows_row491
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 13 := rangeAll_append h11 supRows_row492
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 14 := rangeAll_append h12 supRows_row493
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 15 := rangeAll_append h13 supRows_row494
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      480 16 := rangeAll_append h14 supRows_row495
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
