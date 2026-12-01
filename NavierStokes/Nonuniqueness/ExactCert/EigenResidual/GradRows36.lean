/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows28
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 576 to 591 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
448 to 463 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row576` to `gradRows_row591` (one example): one row each.
* `gradRows_block576` (one example): the rows `576` to `591` together.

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

/-- The node test of the row `j = 576` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row576 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 576 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 577` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row577 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 577 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 578` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row578 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 578 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 579` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row579 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 579 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 580` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row580 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 580 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 581` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row581 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 581 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 582` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row582 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 582 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 583` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row583 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 583 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 584` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row584 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 584 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 585` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row585 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 585 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 586` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row586 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 586 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 587` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row587 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 587 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 588` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row588 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 588 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 589` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row589 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 589 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 590` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row590 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 590 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 591` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row591 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 591 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `576 ≤ j < 592` pass. -/
theorem gradRows_block576 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 576 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 2 := rangeAll_append gradRows_row576 gradRows_row577
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 3 := rangeAll_append h1 gradRows_row578
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 4 := rangeAll_append h2 gradRows_row579
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 5 := rangeAll_append h3 gradRows_row580
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 6 := rangeAll_append h4 gradRows_row581
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 7 := rangeAll_append h5 gradRows_row582
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 8 := rangeAll_append h6 gradRows_row583
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 9 := rangeAll_append h7 gradRows_row584
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 10 := rangeAll_append h8 gradRows_row585
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 11 := rangeAll_append h9 gradRows_row586
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 12 := rangeAll_append h10 gradRows_row587
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 13 := rangeAll_append h11 gradRows_row588
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 14 := rangeAll_append h12 gradRows_row589
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 15 := rangeAll_append h13 gradRows_row590
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      576 16 := rangeAll_append h14 gradRows_row591
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
