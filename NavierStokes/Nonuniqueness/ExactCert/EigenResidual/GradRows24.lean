/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows16
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 384 to 399 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
256 to 271 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row384` to `gradRows_row399` (one example): one row each.
* `gradRows_block384` (one example): the rows `384` to `399` together.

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

/-- The node test of the row `j = 384` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row384 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 384 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 385` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row385 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 385 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 386` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row386 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 386 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 387` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row387 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 387 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 388` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row388 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 388 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 389` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row389 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 389 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 390` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row390 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 390 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 391` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row391 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 391 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 392` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row392 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 392 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 393` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row393 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 393 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 394` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row394 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 394 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 395` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row395 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 395 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 396` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row396 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 396 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 397` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row397 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 397 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 398` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row398 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 398 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 399` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row399 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 399 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `384 ≤ j < 400` pass. -/
theorem gradRows_block384 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 384 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 2 := rangeAll_append gradRows_row384 gradRows_row385
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 3 := rangeAll_append h1 gradRows_row386
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 4 := rangeAll_append h2 gradRows_row387
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 5 := rangeAll_append h3 gradRows_row388
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 6 := rangeAll_append h4 gradRows_row389
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 7 := rangeAll_append h5 gradRows_row390
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 8 := rangeAll_append h6 gradRows_row391
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 9 := rangeAll_append h7 gradRows_row392
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 10 := rangeAll_append h8 gradRows_row393
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 11 := rangeAll_append h9 gradRows_row394
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 12 := rangeAll_append h10 gradRows_row395
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 13 := rangeAll_append h11 gradRows_row396
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 14 := rangeAll_append h12 gradRows_row397
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 15 := rangeAll_append h13 gradRows_row398
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      384 16 := rangeAll_append h14 gradRows_row399
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
