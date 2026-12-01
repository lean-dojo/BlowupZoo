/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows27
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 528 to 543 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 432 to 447 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row528` to `supRows_row543` (one example): one row each.
* `supRows_block528` (one example): the rows `528` to `543` together.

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

/-- The node test of the row `j = 528` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row528 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 528 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 529` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row529 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 529 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 530` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row530 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 530 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 531` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row531 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 531 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 532` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row532 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 532 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 533` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row533 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 533 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 534` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row534 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 534 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 535` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row535 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 535 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 536` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row536 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 536 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 537` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row537 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 537 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 538` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row538 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 538 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 539` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row539 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 539 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 540` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row540 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 540 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 541` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row541 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 541 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 542` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row542 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 542 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 543` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row543 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 543 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `528 ≤ j < 544` pass. -/
theorem supRows_block528 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 528 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 2 := rangeAll_append supRows_row528 supRows_row529
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 3 := rangeAll_append h1 supRows_row530
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 4 := rangeAll_append h2 supRows_row531
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 5 := rangeAll_append h3 supRows_row532
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 6 := rangeAll_append h4 supRows_row533
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 7 := rangeAll_append h5 supRows_row534
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 8 := rangeAll_append h6 supRows_row535
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 9 := rangeAll_append h7 supRows_row536
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 10 := rangeAll_append h8 supRows_row537
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 11 := rangeAll_append h9 supRows_row538
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 12 := rangeAll_append h10 supRows_row539
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 13 := rangeAll_append h11 supRows_row540
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 14 := rangeAll_append h12 supRows_row541
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 15 := rangeAll_append h13 supRows_row542
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      528 16 := rangeAll_append h14 supRows_row543
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
