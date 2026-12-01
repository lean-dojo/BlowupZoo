/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows11
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 304 to 319 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
176 to 191 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row304` to `gradRows_row319` (one example): one row each.
* `gradRows_block304` (one example): the rows `304` to `319` together.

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

/-- The node test of the row `j = 304` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row304 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 304 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 305` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row305 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 305 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 306` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row306 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 306 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 307` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row307 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 307 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 308` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row308 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 308 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 309` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row309 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 309 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 310` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row310 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 310 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 311` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row311 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 311 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 312` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row312 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 312 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 313` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row313 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 313 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 314` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row314 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 314 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 315` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row315 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 315 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 316` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row316 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 316 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 317` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row317 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 317 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 318` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row318 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 318 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 319` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row319 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 319 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `304 ≤ j < 320` pass. -/
theorem gradRows_block304 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 304 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 2 := rangeAll_append gradRows_row304 gradRows_row305
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 3 := rangeAll_append h1 gradRows_row306
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 4 := rangeAll_append h2 gradRows_row307
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 5 := rangeAll_append h3 gradRows_row308
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 6 := rangeAll_append h4 gradRows_row309
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 7 := rangeAll_append h5 gradRows_row310
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 8 := rangeAll_append h6 gradRows_row311
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 9 := rangeAll_append h7 gradRows_row312
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 10 := rangeAll_append h8 gradRows_row313
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 11 := rangeAll_append h9 gradRows_row314
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 12 := rangeAll_append h10 gradRows_row315
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 13 := rangeAll_append h11 gradRows_row316
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 14 := rangeAll_append h12 gradRows_row317
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 15 := rangeAll_append h13 gradRows_row318
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      304 16 := rangeAll_append h14 gradRows_row319
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
