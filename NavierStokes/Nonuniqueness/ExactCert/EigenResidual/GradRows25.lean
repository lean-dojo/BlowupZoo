/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows17
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 400 to 415 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
272 to 287 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row400` to `gradRows_row415` (one example): one row each.
* `gradRows_block400` (one example): the rows `400` to `415` together.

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

/-- The node test of the row `j = 400` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row400 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 400 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 401` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row401 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 401 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 402` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row402 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 402 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 403` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row403 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 403 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 404` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row404 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 404 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 405` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row405 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 405 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 406` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row406 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 406 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 407` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row407 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 407 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 408` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row408 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 408 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 409` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row409 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 409 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 410` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row410 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 410 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 411` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row411 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 411 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 412` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row412 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 412 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 413` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row413 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 413 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 414` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row414 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 414 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 415` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row415 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 415 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `400 ≤ j < 416` pass. -/
theorem gradRows_block400 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 400 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 2 := rangeAll_append gradRows_row400 gradRows_row401
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 3 := rangeAll_append h1 gradRows_row402
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 4 := rangeAll_append h2 gradRows_row403
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 5 := rangeAll_append h3 gradRows_row404
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 6 := rangeAll_append h4 gradRows_row405
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 7 := rangeAll_append h5 gradRows_row406
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 8 := rangeAll_append h6 gradRows_row407
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 9 := rangeAll_append h7 gradRows_row408
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 10 := rangeAll_append h8 gradRows_row409
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 11 := rangeAll_append h9 gradRows_row410
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 12 := rangeAll_append h10 gradRows_row411
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 13 := rangeAll_append h11 gradRows_row412
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 14 := rangeAll_append h12 gradRows_row413
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 15 := rangeAll_append h13 gradRows_row414
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      400 16 := rangeAll_append h14 gradRows_row415
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
