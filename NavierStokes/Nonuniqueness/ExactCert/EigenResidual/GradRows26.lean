/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows18
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 416 to 431 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
288 to 303 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row416` to `gradRows_row431` (one example): one row each.
* `gradRows_block416` (one example): the rows `416` to `431` together.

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

/-- The node test of the row `j = 416` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row416 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 416 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 417` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row417 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 417 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 418` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row418 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 418 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 419` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row419 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 419 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 420` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row420 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 420 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 421` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row421 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 421 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 422` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row422 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 422 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 423` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row423 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 423 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 424` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row424 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 424 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 425` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row425 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 425 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 426` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row426 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 426 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 427` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row427 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 427 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 428` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row428 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 428 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 429` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row429 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 429 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 430` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row430 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 430 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 431` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row431 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 431 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `416 ≤ j < 432` pass. -/
theorem gradRows_block416 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 416 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 2 := rangeAll_append gradRows_row416 gradRows_row417
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 3 := rangeAll_append h1 gradRows_row418
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 4 := rangeAll_append h2 gradRows_row419
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 5 := rangeAll_append h3 gradRows_row420
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 6 := rangeAll_append h4 gradRows_row421
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 7 := rangeAll_append h5 gradRows_row422
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 8 := rangeAll_append h6 gradRows_row423
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 9 := rangeAll_append h7 gradRows_row424
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 10 := rangeAll_append h8 gradRows_row425
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 11 := rangeAll_append h9 gradRows_row426
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 12 := rangeAll_append h10 gradRows_row427
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 13 := rangeAll_append h11 gradRows_row428
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 14 := rangeAll_append h12 gradRows_row429
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 15 := rangeAll_append h13 gradRows_row430
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      416 16 := rangeAll_append h14 gradRows_row431
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
