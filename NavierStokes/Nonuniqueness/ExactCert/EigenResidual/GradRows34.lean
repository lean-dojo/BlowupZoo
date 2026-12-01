/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows26
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 544 to 559 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
416 to 431 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row544` to `gradRows_row559` (one example): one row each.
* `gradRows_block544` (one example): the rows `544` to `559` together.

## Relations

The test is `gradRowCheckAt` of `EigenResidual.GradProgram`. The row checks of (4.66) and the node
tests of (4.68) have the same form of modules (`Rows*`, `SupRows*`). `EigenResidual.GradRows` joins
the blocks, and `EigenResidual.GradNode` says what a passing test gives.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The node test of the row `j = 544` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row544 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 544 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 545` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row545 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 545 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 546` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row546 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 546 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 547` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row547 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 547 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 548` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row548 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 548 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 549` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row549 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 549 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 550` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row550 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 550 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 551` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row551 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 551 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 552` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row552 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 552 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 553` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row553 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 553 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 554` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row554 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 554 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 555` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row555 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 555 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 556` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row556 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 556 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 557` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row557 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 557 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 558` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row558 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 558 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 559` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row559 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 559 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `544 ≤ j < 560` pass. -/
theorem gradRows_block544 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 544 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 2 := rangeAll_append gradRows_row544 gradRows_row545
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 3 := rangeAll_append h1 gradRows_row546
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 4 := rangeAll_append h2 gradRows_row547
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 5 := rangeAll_append h3 gradRows_row548
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 6 := rangeAll_append h4 gradRows_row549
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 7 := rangeAll_append h5 gradRows_row550
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 8 := rangeAll_append h6 gradRows_row551
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 9 := rangeAll_append h7 gradRows_row552
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 10 := rangeAll_append h8 gradRows_row553
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 11 := rangeAll_append h9 gradRows_row554
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 12 := rangeAll_append h10 gradRows_row555
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 13 := rangeAll_append h11 gradRows_row556
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 14 := rangeAll_append h12 gradRows_row557
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 15 := rangeAll_append h13 gradRows_row558
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      544 16 := rangeAll_append h14 gradRows_row559
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
