/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows44
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 832 to 847 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
704 to 719 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row832` to `gradRows_row847` (one example): one row each.
* `gradRows_block832` (one example): the rows `832` to `847` together.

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

/-- The node test of the row `j = 832` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row832 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 832 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 833` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row833 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 833 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 834` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row834 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 834 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 835` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row835 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 835 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 836` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row836 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 836 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 837` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row837 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 837 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 838` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row838 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 838 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 839` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row839 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 839 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 840` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row840 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 840 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 841` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row841 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 841 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 842` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row842 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 842 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 843` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row843 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 843 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 844` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row844 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 844 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 845` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row845 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 845 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 846` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row846 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 846 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 847` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row847 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 847 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `832 ≤ j < 848` pass. -/
theorem gradRows_block832 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 832 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 2 := rangeAll_append gradRows_row832 gradRows_row833
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 3 := rangeAll_append h1 gradRows_row834
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 4 := rangeAll_append h2 gradRows_row835
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 5 := rangeAll_append h3 gradRows_row836
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 6 := rangeAll_append h4 gradRows_row837
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 7 := rangeAll_append h5 gradRows_row838
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 8 := rangeAll_append h6 gradRows_row839
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 9 := rangeAll_append h7 gradRows_row840
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 10 := rangeAll_append h8 gradRows_row841
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 11 := rangeAll_append h9 gradRows_row842
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 12 := rangeAll_append h10 gradRows_row843
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 13 := rangeAll_append h11 gradRows_row844
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 14 := rangeAll_append h12 gradRows_row845
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 15 := rangeAll_append h13 gradRows_row846
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      832 16 := rangeAll_append h14 gradRows_row847
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
