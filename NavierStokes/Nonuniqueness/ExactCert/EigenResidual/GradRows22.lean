/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows14
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 352 to 367 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
224 to 239 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row352` to `gradRows_row367` (one example): one row each.
* `gradRows_block352` (one example): the rows `352` to `367` together.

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

/-- The node test of the row `j = 352` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row352 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 352 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 353` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row353 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 353 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 354` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row354 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 354 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 355` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row355 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 355 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 356` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row356 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 356 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 357` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row357 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 357 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 358` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row358 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 358 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 359` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row359 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 359 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 360` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row360 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 360 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 361` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row361 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 361 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 362` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row362 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 362 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 363` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row363 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 363 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 364` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row364 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 364 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 365` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row365 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 365 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 366` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row366 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 366 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 367` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row367 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 367 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `352 ≤ j < 368` pass. -/
theorem gradRows_block352 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 352 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 2 := rangeAll_append gradRows_row352 gradRows_row353
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 3 := rangeAll_append h1 gradRows_row354
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 4 := rangeAll_append h2 gradRows_row355
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 5 := rangeAll_append h3 gradRows_row356
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 6 := rangeAll_append h4 gradRows_row357
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 7 := rangeAll_append h5 gradRows_row358
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 8 := rangeAll_append h6 gradRows_row359
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 9 := rangeAll_append h7 gradRows_row360
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 10 := rangeAll_append h8 gradRows_row361
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 11 := rangeAll_append h9 gradRows_row362
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 12 := rangeAll_append h10 gradRows_row363
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 13 := rangeAll_append h11 gradRows_row364
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 14 := rangeAll_append h12 gradRows_row365
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 15 := rangeAll_append h13 gradRows_row366
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      352 16 := rangeAll_append h14 gradRows_row367
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
