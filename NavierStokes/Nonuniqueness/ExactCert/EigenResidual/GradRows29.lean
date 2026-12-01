/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows21
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 464 to 479 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
336 to 351 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row464` to `gradRows_row479` (one example): one row each.
* `gradRows_block464` (one example): the rows `464` to `479` together.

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

/-- The node test of the row `j = 464` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row464 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 464 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 465` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row465 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 465 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 466` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row466 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 466 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 467` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row467 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 467 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 468` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row468 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 468 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 469` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row469 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 469 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 470` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row470 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 470 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 471` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row471 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 471 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 472` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row472 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 472 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 473` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row473 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 473 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 474` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row474 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 474 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 475` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row475 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 475 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 476` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row476 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 476 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 477` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row477 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 477 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 478` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row478 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 478 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 479` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row479 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 479 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `464 ≤ j < 480` pass. -/
theorem gradRows_block464 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 464 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 2 := rangeAll_append gradRows_row464 gradRows_row465
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 3 := rangeAll_append h1 gradRows_row466
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 4 := rangeAll_append h2 gradRows_row467
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 5 := rangeAll_append h3 gradRows_row468
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 6 := rangeAll_append h4 gradRows_row469
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 7 := rangeAll_append h5 gradRows_row470
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 8 := rangeAll_append h6 gradRows_row471
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 9 := rangeAll_append h7 gradRows_row472
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 10 := rangeAll_append h8 gradRows_row473
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 11 := rangeAll_append h9 gradRows_row474
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 12 := rangeAll_append h10 gradRows_row475
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 13 := rangeAll_append h11 gradRows_row476
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 14 := rangeAll_append h12 gradRows_row477
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 15 := rangeAll_append h13 gradRows_row478
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      464 16 := rangeAll_append h14 gradRows_row479
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
