/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows24
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 512 to 527 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
384 to 399 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row512` to `gradRows_row527` (one example): one row each.
* `gradRows_block512` (one example): the rows `512` to `527` together.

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

/-- The node test of the row `j = 512` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row512 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 512 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 513` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row513 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 513 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 514` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row514 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 514 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 515` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row515 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 515 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 516` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row516 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 516 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 517` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row517 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 517 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 518` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row518 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 518 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 519` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row519 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 519 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 520` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row520 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 520 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 521` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row521 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 521 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 522` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row522 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 522 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 523` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row523 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 523 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 524` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row524 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 524 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 525` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row525 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 525 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 526` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row526 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 526 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 527` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row527 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 527 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `512 ≤ j < 528` pass. -/
theorem gradRows_block512 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 512 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 2 := rangeAll_append gradRows_row512 gradRows_row513
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 3 := rangeAll_append h1 gradRows_row514
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 4 := rangeAll_append h2 gradRows_row515
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 5 := rangeAll_append h3 gradRows_row516
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 6 := rangeAll_append h4 gradRows_row517
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 7 := rangeAll_append h5 gradRows_row518
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 8 := rangeAll_append h6 gradRows_row519
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 9 := rangeAll_append h7 gradRows_row520
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 10 := rangeAll_append h8 gradRows_row521
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 11 := rangeAll_append h9 gradRows_row522
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 12 := rangeAll_append h10 gradRows_row523
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 13 := rangeAll_append h11 gradRows_row524
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 14 := rangeAll_append h12 gradRows_row525
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 15 := rangeAll_append h13 gradRows_row526
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      512 16 := rangeAll_append h14 gradRows_row527
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
