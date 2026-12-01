/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows22
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 480 to 495 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
352 to 367 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row480` to `gradRows_row495` (one example): one row each.
* `gradRows_block480` (one example): the rows `480` to `495` together.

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

/-- The node test of the row `j = 480` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row480 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 480 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 481` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row481 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 481 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 482` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row482 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 482 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 483` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row483 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 483 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 484` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row484 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 484 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 485` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row485 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 485 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 486` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row486 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 486 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 487` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row487 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 487 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 488` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row488 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 488 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 489` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row489 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 489 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 490` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row490 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 490 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 491` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row491 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 491 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 492` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row492 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 492 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 493` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row493 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 493 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 494` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row494 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 494 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 495` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row495 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 495 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `480 ≤ j < 496` pass. -/
theorem gradRows_block480 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 480 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 2 := rangeAll_append gradRows_row480 gradRows_row481
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 3 := rangeAll_append h1 gradRows_row482
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 4 := rangeAll_append h2 gradRows_row483
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 5 := rangeAll_append h3 gradRows_row484
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 6 := rangeAll_append h4 gradRows_row485
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 7 := rangeAll_append h5 gradRows_row486
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 8 := rangeAll_append h6 gradRows_row487
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 9 := rangeAll_append h7 gradRows_row488
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 10 := rangeAll_append h8 gradRows_row489
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 11 := rangeAll_append h9 gradRows_row490
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 12 := rangeAll_append h10 gradRows_row491
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 13 := rangeAll_append h11 gradRows_row492
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 14 := rangeAll_append h12 gradRows_row493
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 15 := rangeAll_append h13 gradRows_row494
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      480 16 := rangeAll_append h14 gradRows_row495
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
