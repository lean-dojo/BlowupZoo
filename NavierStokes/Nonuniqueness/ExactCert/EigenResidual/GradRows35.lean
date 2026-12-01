/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows27
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 560 to 575 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
432 to 447 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row560` to `gradRows_row575` (one example): one row each.
* `gradRows_block560` (one example): the rows `560` to `575` together.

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

/-- The node test of the row `j = 560` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row560 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 560 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 561` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row561 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 561 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 562` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row562 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 562 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 563` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row563 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 563 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 564` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row564 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 564 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 565` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row565 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 565 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 566` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row566 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 566 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 567` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row567 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 567 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 568` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row568 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 568 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 569` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row569 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 569 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 570` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row570 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 570 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 571` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row571 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 571 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 572` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row572 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 572 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 573` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row573 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 573 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 574` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row574 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 574 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 575` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row575 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 575 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `560 ≤ j < 576` pass. -/
theorem gradRows_block560 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 560 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 2 := rangeAll_append gradRows_row560 gradRows_row561
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 3 := rangeAll_append h1 gradRows_row562
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 4 := rangeAll_append h2 gradRows_row563
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 5 := rangeAll_append h3 gradRows_row564
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 6 := rangeAll_append h4 gradRows_row565
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 7 := rangeAll_append h5 gradRows_row566
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 8 := rangeAll_append h6 gradRows_row567
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 9 := rangeAll_append h7 gradRows_row568
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 10 := rangeAll_append h8 gradRows_row569
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 11 := rangeAll_append h9 gradRows_row570
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 12 := rangeAll_append h10 gradRows_row571
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 13 := rangeAll_append h11 gradRows_row572
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 14 := rangeAll_append h12 gradRows_row573
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 15 := rangeAll_append h13 gradRows_row574
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      560 16 := rangeAll_append h14 gradRows_row575
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
