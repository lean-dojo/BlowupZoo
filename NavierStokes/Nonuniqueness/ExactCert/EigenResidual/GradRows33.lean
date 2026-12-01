/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows25
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 528 to 543 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
400 to 415 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row528` to `gradRows_row543` (one example): one row each.
* `gradRows_block528` (one example): the rows `528` to `543` together.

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

/-- The node test of the row `j = 528` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row528 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 528 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 529` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row529 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 529 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 530` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row530 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 530 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 531` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row531 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 531 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 532` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row532 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 532 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 533` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row533 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 533 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 534` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row534 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 534 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 535` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row535 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 535 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 536` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row536 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 536 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 537` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row537 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 537 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 538` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row538 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 538 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 539` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row539 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 539 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 540` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row540 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 540 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 541` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row541 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 541 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 542` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row542 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 542 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 543` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row543 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 543 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `528 ≤ j < 544` pass. -/
theorem gradRows_block528 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 528 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 2 := rangeAll_append gradRows_row528 gradRows_row529
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 3 := rangeAll_append h1 gradRows_row530
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 4 := rangeAll_append h2 gradRows_row531
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 5 := rangeAll_append h3 gradRows_row532
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 6 := rangeAll_append h4 gradRows_row533
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 7 := rangeAll_append h5 gradRows_row534
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 8 := rangeAll_append h6 gradRows_row535
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 9 := rangeAll_append h7 gradRows_row536
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 10 := rangeAll_append h8 gradRows_row537
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 11 := rangeAll_append h9 gradRows_row538
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 12 := rangeAll_append h10 gradRows_row539
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 13 := rangeAll_append h11 gradRows_row540
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 14 := rangeAll_append h12 gradRows_row541
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 15 := rangeAll_append h13 gradRows_row542
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      528 16 := rangeAll_append h14 gradRows_row543
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
