/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows37
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 720 to 735 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
592 to 607 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row720` to `gradRows_row735` (one example): one row each.
* `gradRows_block720` (one example): the rows `720` to `735` together.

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

/-- The node test of the row `j = 720` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row720 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 720 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 721` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row721 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 721 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 722` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row722 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 722 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 723` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row723 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 723 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 724` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row724 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 724 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 725` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row725 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 725 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 726` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row726 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 726 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 727` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row727 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 727 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 728` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row728 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 728 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 729` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row729 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 729 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 730` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row730 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 730 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 731` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row731 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 731 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 732` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row732 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 732 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 733` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row733 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 733 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 734` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row734 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 734 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 735` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row735 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 735 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `720 ≤ j < 736` pass. -/
theorem gradRows_block720 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 720 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 2 := rangeAll_append gradRows_row720 gradRows_row721
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 3 := rangeAll_append h1 gradRows_row722
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 4 := rangeAll_append h2 gradRows_row723
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 5 := rangeAll_append h3 gradRows_row724
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 6 := rangeAll_append h4 gradRows_row725
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 7 := rangeAll_append h5 gradRows_row726
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 8 := rangeAll_append h6 gradRows_row727
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 9 := rangeAll_append h7 gradRows_row728
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 10 := rangeAll_append h8 gradRows_row729
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 11 := rangeAll_append h9 gradRows_row730
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 12 := rangeAll_append h10 gradRows_row731
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 13 := rangeAll_append h11 gradRows_row732
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 14 := rangeAll_append h12 gradRows_row733
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 15 := rangeAll_append h13 gradRows_row734
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      720 16 := rangeAll_append h14 gradRows_row735
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
