/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows30
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 608 to 623 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
480 to 495 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row608` to `gradRows_row623` (one example): one row each.
* `gradRows_block608` (one example): the rows `608` to `623` together.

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

/-- The node test of the row `j = 608` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row608 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 608 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 609` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row609 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 609 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 610` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row610 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 610 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 611` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row611 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 611 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 612` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row612 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 612 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 613` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row613 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 613 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 614` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row614 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 614 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 615` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row615 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 615 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 616` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row616 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 616 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 617` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row617 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 617 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 618` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row618 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 618 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 619` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row619 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 619 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 620` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row620 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 620 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 621` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row621 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 621 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 622` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row622 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 622 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 623` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row623 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 623 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `608 ≤ j < 624` pass. -/
theorem gradRows_block608 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 608 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 2 := rangeAll_append gradRows_row608 gradRows_row609
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 3 := rangeAll_append h1 gradRows_row610
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 4 := rangeAll_append h2 gradRows_row611
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 5 := rangeAll_append h3 gradRows_row612
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 6 := rangeAll_append h4 gradRows_row613
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 7 := rangeAll_append h5 gradRows_row614
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 8 := rangeAll_append h6 gradRows_row615
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 9 := rangeAll_append h7 gradRows_row616
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 10 := rangeAll_append h8 gradRows_row617
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 11 := rangeAll_append h9 gradRows_row618
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 12 := rangeAll_append h10 gradRows_row619
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 13 := rangeAll_append h11 gradRows_row620
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 14 := rangeAll_append h12 gradRows_row621
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 15 := rangeAll_append h13 gradRows_row622
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      608 16 := rangeAll_append h14 gradRows_row623
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
