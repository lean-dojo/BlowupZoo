/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows26
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 512 to 527 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 416 to 431 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row512` to `supRows_row527` (one example): one row each.
* `supRows_block512` (one example): the rows `512` to `527` together.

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

/-- The node test of the row `j = 512` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row512 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 512 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 513` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row513 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 513 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 514` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row514 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 514 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 515` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row515 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 515 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 516` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row516 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 516 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 517` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row517 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 517 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 518` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row518 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 518 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 519` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row519 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 519 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 520` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row520 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 520 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 521` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row521 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 521 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 522` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row522 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 522 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 523` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row523 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 523 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 524` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row524 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 524 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 525` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row525 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 525 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 526` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row526 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 526 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 527` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row527 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 527 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `512 ≤ j < 528` pass. -/
theorem supRows_block512 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 512 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 2 := rangeAll_append supRows_row512 supRows_row513
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 3 := rangeAll_append h1 supRows_row514
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 4 := rangeAll_append h2 supRows_row515
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 5 := rangeAll_append h3 supRows_row516
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 6 := rangeAll_append h4 supRows_row517
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 7 := rangeAll_append h5 supRows_row518
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 8 := rangeAll_append h6 supRows_row519
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 9 := rangeAll_append h7 supRows_row520
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 10 := rangeAll_append h8 supRows_row521
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 11 := rangeAll_append h9 supRows_row522
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 12 := rangeAll_append h10 supRows_row523
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 13 := rangeAll_append h11 supRows_row524
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 14 := rangeAll_append h12 supRows_row525
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 15 := rangeAll_append h13 supRows_row526
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      512 16 := rangeAll_append h14 supRows_row527
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
