/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows0
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 128 to 143 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
0 to 15 only to be built after it: the 8 chains of modules keep the number of tests that run at the
same time at 8.

## Main results

* `gradRows_row128` to `gradRows_row143` (one example): one row each.
* `gradRows_block128` (one example): the rows `128` to `143` together.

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

/-- The node test of the row `j = 128` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row128 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 128 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 129` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row129 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 129 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 130` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row130 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 130 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 131` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row131 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 131 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 132` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row132 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 132 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 133` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row133 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 133 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 134` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row134 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 134 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 135` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row135 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 135 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 136` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row136 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 136 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 137` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row137 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 137 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 138` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row138 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 138 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 139` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row139 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 139 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 140` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row140 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 140 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 141` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row141 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 141 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 142` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row142 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 142 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 143` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row143 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 143 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `128 ≤ j < 144` pass. -/
theorem gradRows_block128 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 128 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 2 := rangeAll_append gradRows_row128 gradRows_row129
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 3 := rangeAll_append h1 gradRows_row130
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 4 := rangeAll_append h2 gradRows_row131
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 5 := rangeAll_append h3 gradRows_row132
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 6 := rangeAll_append h4 gradRows_row133
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 7 := rangeAll_append h5 gradRows_row134
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 8 := rangeAll_append h6 gradRows_row135
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 9 := rangeAll_append h7 gradRows_row136
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 10 := rangeAll_append h8 gradRows_row137
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 11 := rangeAll_append h9 gradRows_row138
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 12 := rangeAll_append h10 gradRows_row139
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 13 := rangeAll_append h11 gradRows_row140
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 14 := rangeAll_append h12 gradRows_row141
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 15 := rangeAll_append h13 gradRows_row142
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      128 16 := rangeAll_append h14 gradRows_row143
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
