/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows13
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 336 to 351 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
208 to 223 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row336` to `gradRows_row351` (one example): one row each.
* `gradRows_block336` (one example): the rows `336` to `351` together.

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

/-- The node test of the row `j = 336` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row336 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 336 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 337` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row337 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 337 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 338` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row338 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 338 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 339` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row339 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 339 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 340` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row340 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 340 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 341` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row341 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 341 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 342` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row342 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 342 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 343` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row343 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 343 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 344` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row344 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 344 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 345` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row345 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 345 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 346` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row346 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 346 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 347` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row347 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 347 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 348` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row348 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 348 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 349` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row349 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 349 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 350` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row350 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 350 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 351` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row351 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 351 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `336 ≤ j < 352` pass. -/
theorem gradRows_block336 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 336 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 2 := rangeAll_append gradRows_row336 gradRows_row337
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 3 := rangeAll_append h1 gradRows_row338
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 4 := rangeAll_append h2 gradRows_row339
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 5 := rangeAll_append h3 gradRows_row340
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 6 := rangeAll_append h4 gradRows_row341
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 7 := rangeAll_append h5 gradRows_row342
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 8 := rangeAll_append h6 gradRows_row343
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 9 := rangeAll_append h7 gradRows_row344
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 10 := rangeAll_append h8 gradRows_row345
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 11 := rangeAll_append h9 gradRows_row346
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 12 := rangeAll_append h10 gradRows_row347
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 13 := rangeAll_append h11 gradRows_row348
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 14 := rangeAll_append h12 gradRows_row349
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 15 := rangeAll_append h13 gradRows_row350
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      336 16 := rangeAll_append h14 gradRows_row351
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
