/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows9
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 272 to 287 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
144 to 159 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row272` to `gradRows_row287` (one example): one row each.
* `gradRows_block272` (one example): the rows `272` to `287` together.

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

/-- The node test of the row `j = 272` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row272 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 272 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 273` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row273 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 273 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 274` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row274 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 274 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 275` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row275 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 275 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 276` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row276 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 276 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 277` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row277 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 277 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 278` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row278 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 278 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 279` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row279 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 279 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 280` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row280 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 280 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 281` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row281 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 281 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 282` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row282 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 282 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 283` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row283 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 283 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 284` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row284 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 284 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 285` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row285 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 285 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 286` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row286 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 286 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 287` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row287 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 287 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `272 ≤ j < 288` pass. -/
theorem gradRows_block272 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 272 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 2 := rangeAll_append gradRows_row272 gradRows_row273
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 3 := rangeAll_append h1 gradRows_row274
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 4 := rangeAll_append h2 gradRows_row275
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 5 := rangeAll_append h3 gradRows_row276
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 6 := rangeAll_append h4 gradRows_row277
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 7 := rangeAll_append h5 gradRows_row278
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 8 := rangeAll_append h6 gradRows_row279
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 9 := rangeAll_append h7 gradRows_row280
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 10 := rangeAll_append h8 gradRows_row281
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 11 := rangeAll_append h9 gradRows_row282
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 12 := rangeAll_append h10 gradRows_row283
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 13 := rangeAll_append h11 gradRows_row284
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 14 := rangeAll_append h12 gradRows_row285
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 15 := rangeAll_append h13 gradRows_row286
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      272 16 := rangeAll_append h14 gradRows_row287
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
