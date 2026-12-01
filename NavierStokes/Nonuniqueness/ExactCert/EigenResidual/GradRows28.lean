/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows20
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 448 to 463 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
320 to 335 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row448` to `gradRows_row463` (one example): one row each.
* `gradRows_block448` (one example): the rows `448` to `463` together.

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

/-- The node test of the row `j = 448` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row448 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 448 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 449` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row449 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 449 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 450` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row450 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 450 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 451` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row451 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 451 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 452` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row452 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 452 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 453` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row453 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 453 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 454` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row454 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 454 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 455` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row455 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 455 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 456` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row456 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 456 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 457` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row457 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 457 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 458` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row458 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 458 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 459` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row459 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 459 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 460` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row460 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 460 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 461` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row461 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 461 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 462` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row462 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 462 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 463` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row463 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 463 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `448 ≤ j < 464` pass. -/
theorem gradRows_block448 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 448 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 2 := rangeAll_append gradRows_row448 gradRows_row449
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 3 := rangeAll_append h1 gradRows_row450
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 4 := rangeAll_append h2 gradRows_row451
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 5 := rangeAll_append h3 gradRows_row452
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 6 := rangeAll_append h4 gradRows_row453
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 7 := rangeAll_append h5 gradRows_row454
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 8 := rangeAll_append h6 gradRows_row455
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 9 := rangeAll_append h7 gradRows_row456
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 10 := rangeAll_append h8 gradRows_row457
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 11 := rangeAll_append h9 gradRows_row458
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 12 := rangeAll_append h10 gradRows_row459
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 13 := rangeAll_append h11 gradRows_row460
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 14 := rangeAll_append h12 gradRows_row461
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 15 := rangeAll_append h13 gradRows_row462
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      448 16 := rangeAll_append h14 gradRows_row463
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
