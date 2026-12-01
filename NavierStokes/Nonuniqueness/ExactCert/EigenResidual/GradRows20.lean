/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows12
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 320 to 335 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
192 to 207 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row320` to `gradRows_row335` (one example): one row each.
* `gradRows_block320` (one example): the rows `320` to `335` together.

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

/-- The node test of the row `j = 320` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row320 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 320 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 321` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row321 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 321 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 322` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row322 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 322 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 323` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row323 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 323 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 324` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row324 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 324 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 325` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row325 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 325 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 326` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row326 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 326 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 327` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row327 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 327 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 328` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row328 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 328 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 329` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row329 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 329 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 330` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row330 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 330 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 331` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row331 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 331 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 332` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row332 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 332 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 333` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row333 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 333 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 334` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row334 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 334 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 335` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row335 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 335 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `320 ≤ j < 336` pass. -/
theorem gradRows_block320 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 320 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 2 := rangeAll_append gradRows_row320 gradRows_row321
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 3 := rangeAll_append h1 gradRows_row322
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 4 := rangeAll_append h2 gradRows_row323
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 5 := rangeAll_append h3 gradRows_row324
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 6 := rangeAll_append h4 gradRows_row325
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 7 := rangeAll_append h5 gradRows_row326
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 8 := rangeAll_append h6 gradRows_row327
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 9 := rangeAll_append h7 gradRows_row328
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 10 := rangeAll_append h8 gradRows_row329
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 11 := rangeAll_append h9 gradRows_row330
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 12 := rangeAll_append h10 gradRows_row331
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 13 := rangeAll_append h11 gradRows_row332
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 14 := rangeAll_append h12 gradRows_row333
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 15 := rangeAll_append h13 gradRows_row334
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      320 16 := rangeAll_append h14 gradRows_row335
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
