/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows29
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 592 to 607 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
464 to 479 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row592` to `gradRows_row607` (one example): one row each.
* `gradRows_block592` (one example): the rows `592` to `607` together.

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

/-- The node test of the row `j = 592` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row592 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 592 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 593` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row593 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 593 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 594` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row594 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 594 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 595` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row595 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 595 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 596` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row596 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 596 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 597` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row597 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 597 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 598` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row598 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 598 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 599` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row599 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 599 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 600` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row600 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 600 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 601` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row601 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 601 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 602` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row602 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 602 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 603` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row603 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 603 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 604` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row604 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 604 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 605` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row605 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 605 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 606` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row606 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 606 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 607` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row607 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 607 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `592 ≤ j < 608` pass. -/
theorem gradRows_block592 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 592 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 2 := rangeAll_append gradRows_row592 gradRows_row593
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 3 := rangeAll_append h1 gradRows_row594
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 4 := rangeAll_append h2 gradRows_row595
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 5 := rangeAll_append h3 gradRows_row596
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 6 := rangeAll_append h4 gradRows_row597
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 7 := rangeAll_append h5 gradRows_row598
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 8 := rangeAll_append h6 gradRows_row599
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 9 := rangeAll_append h7 gradRows_row600
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 10 := rangeAll_append h8 gradRows_row601
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 11 := rangeAll_append h9 gradRows_row602
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 12 := rangeAll_append h10 gradRows_row603
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 13 := rangeAll_append h11 gradRows_row604
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 14 := rangeAll_append h12 gradRows_row605
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 15 := rangeAll_append h13 gradRows_row606
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      592 16 := rangeAll_append h14 gradRows_row607
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
