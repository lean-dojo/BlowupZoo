/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows15
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 368 to 383 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
240 to 255 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row368` to `gradRows_row383` (one example): one row each.
* `gradRows_block368` (one example): the rows `368` to `383` together.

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

/-- The node test of the row `j = 368` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row368 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 368 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 369` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row369 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 369 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 370` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row370 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 370 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 371` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row371 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 371 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 372` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row372 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 372 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 373` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row373 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 373 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 374` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row374 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 374 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 375` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row375 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 375 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 376` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row376 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 376 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 377` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row377 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 377 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 378` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row378 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 378 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 379` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row379 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 379 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 380` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row380 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 380 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 381` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row381 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 381 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 382` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row382 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 382 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 383` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row383 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 383 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `368 ≤ j < 384` pass. -/
theorem gradRows_block368 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 368 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 2 := rangeAll_append gradRows_row368 gradRows_row369
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 3 := rangeAll_append h1 gradRows_row370
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 4 := rangeAll_append h2 gradRows_row371
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 5 := rangeAll_append h3 gradRows_row372
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 6 := rangeAll_append h4 gradRows_row373
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 7 := rangeAll_append h5 gradRows_row374
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 8 := rangeAll_append h6 gradRows_row375
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 9 := rangeAll_append h7 gradRows_row376
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 10 := rangeAll_append h8 gradRows_row377
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 11 := rangeAll_append h9 gradRows_row378
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 12 := rangeAll_append h10 gradRows_row379
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 13 := rangeAll_append h11 gradRows_row380
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 14 := rangeAll_append h12 gradRows_row381
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 15 := rangeAll_append h13 gradRows_row382
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      368 16 := rangeAll_append h14 gradRows_row383
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
