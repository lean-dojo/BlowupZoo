/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows19
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 432 to 447 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
304 to 319 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row432` to `gradRows_row447` (one example): one row each.
* `gradRows_block432` (one example): the rows `432` to `447` together.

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

/-- The node test of the row `j = 432` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row432 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 432 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 433` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row433 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 433 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 434` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row434 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 434 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 435` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row435 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 435 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 436` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row436 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 436 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 437` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row437 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 437 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 438` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row438 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 438 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 439` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row439 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 439 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 440` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row440 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 440 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 441` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row441 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 441 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 442` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row442 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 442 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 443` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row443 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 443 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 444` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row444 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 444 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 445` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row445 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 445 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 446` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row446 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 446 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 447` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row447 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 447 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `432 ≤ j < 448` pass. -/
theorem gradRows_block432 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 432 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 2 := rangeAll_append gradRows_row432 gradRows_row433
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 3 := rangeAll_append h1 gradRows_row434
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 4 := rangeAll_append h2 gradRows_row435
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 5 := rangeAll_append h3 gradRows_row436
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 6 := rangeAll_append h4 gradRows_row437
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 7 := rangeAll_append h5 gradRows_row438
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 8 := rangeAll_append h6 gradRows_row439
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 9 := rangeAll_append h7 gradRows_row440
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 10 := rangeAll_append h8 gradRows_row441
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 11 := rangeAll_append h9 gradRows_row442
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 12 := rangeAll_append h10 gradRows_row443
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 13 := rangeAll_append h11 gradRows_row444
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 14 := rangeAll_append h12 gradRows_row445
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 15 := rangeAll_append h13 gradRows_row446
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      432 16 := rangeAll_append h14 gradRows_row447
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
