/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows23
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 496 to 511 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
368 to 383 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row496` to `gradRows_row511` (one example): one row each.
* `gradRows_block496` (one example): the rows `496` to `511` together.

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

/-- The node test of the row `j = 496` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row496 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 496 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 497` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row497 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 497 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 498` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row498 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 498 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 499` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row499 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 499 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 500` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row500 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 500 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 501` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row501 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 501 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 502` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row502 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 502 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 503` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row503 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 503 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 504` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row504 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 504 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 505` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row505 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 505 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 506` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row506 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 506 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 507` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row507 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 507 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 508` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row508 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 508 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 509` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row509 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 509 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 510` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row510 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 510 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 511` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row511 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 511 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `496 ≤ j < 512` pass. -/
theorem gradRows_block496 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 496 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 2 := rangeAll_append gradRows_row496 gradRows_row497
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 3 := rangeAll_append h1 gradRows_row498
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 4 := rangeAll_append h2 gradRows_row499
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 5 := rangeAll_append h3 gradRows_row500
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 6 := rangeAll_append h4 gradRows_row501
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 7 := rangeAll_append h5 gradRows_row502
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 8 := rangeAll_append h6 gradRows_row503
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 9 := rangeAll_append h7 gradRows_row504
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 10 := rangeAll_append h8 gradRows_row505
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 11 := rangeAll_append h9 gradRows_row506
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 12 := rangeAll_append h10 gradRows_row507
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 13 := rangeAll_append h11 gradRows_row508
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 14 := rangeAll_append h12 gradRows_row509
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 15 := rangeAll_append h13 gradRows_row510
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      496 16 := rangeAll_append h14 gradRows_row511
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
