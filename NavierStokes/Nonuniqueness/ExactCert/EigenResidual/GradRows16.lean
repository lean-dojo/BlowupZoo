/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows8
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 256 to 271 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
128 to 143 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row256` to `gradRows_row271` (one example): one row each.
* `gradRows_block256` (one example): the rows `256` to `271` together.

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

/-- The node test of the row `j = 256` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row256 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 256 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 257` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row257 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 257 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 258` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row258 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 258 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 259` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row259 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 259 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 260` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row260 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 260 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 261` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row261 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 261 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 262` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row262 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 262 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 263` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row263 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 263 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 264` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row264 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 264 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 265` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row265 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 265 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 266` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row266 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 266 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 267` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row267 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 267 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 268` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row268 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 268 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 269` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row269 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 269 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 270` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row270 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 270 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 271` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row271 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 271 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `256 ≤ j < 272` pass. -/
theorem gradRows_block256 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 256 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 2 := rangeAll_append gradRows_row256 gradRows_row257
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 3 := rangeAll_append h1 gradRows_row258
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 4 := rangeAll_append h2 gradRows_row259
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 5 := rangeAll_append h3 gradRows_row260
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 6 := rangeAll_append h4 gradRows_row261
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 7 := rangeAll_append h5 gradRows_row262
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 8 := rangeAll_append h6 gradRows_row263
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 9 := rangeAll_append h7 gradRows_row264
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 10 := rangeAll_append h8 gradRows_row265
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 11 := rangeAll_append h9 gradRows_row266
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 12 := rangeAll_append h10 gradRows_row267
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 13 := rangeAll_append h11 gradRows_row268
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 14 := rangeAll_append h12 gradRows_row269
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 15 := rangeAll_append h13 gradRows_row270
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      256 16 := rangeAll_append h14 gradRows_row271
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
