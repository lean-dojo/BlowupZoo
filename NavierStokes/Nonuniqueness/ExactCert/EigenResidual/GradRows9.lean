/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows1
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 144 to 159 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
16 to 31 only to be built after it: the 8 chains of modules keep the number of tests that run at the
same time at 8.

## Main results

* `gradRows_row144` to `gradRows_row159` (one example): one row each.
* `gradRows_block144` (one example): the rows `144` to `159` together.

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

/-- The node test of the row `j = 144` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row144 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 144 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 145` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row145 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 145 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 146` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row146 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 146 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 147` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row147 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 147 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 148` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row148 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 148 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 149` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row149 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 149 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 150` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row150 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 150 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 151` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row151 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 151 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 152` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row152 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 152 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 153` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row153 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 153 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 154` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row154 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 154 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 155` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row155 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 155 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 156` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row156 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 156 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 157` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row157 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 157 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 158` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row158 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 158 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 159` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row159 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 159 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `144 ≤ j < 160` pass. -/
theorem gradRows_block144 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 144 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 2 := rangeAll_append gradRows_row144 gradRows_row145
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 3 := rangeAll_append h1 gradRows_row146
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 4 := rangeAll_append h2 gradRows_row147
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 5 := rangeAll_append h3 gradRows_row148
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 6 := rangeAll_append h4 gradRows_row149
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 7 := rangeAll_append h5 gradRows_row150
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 8 := rangeAll_append h6 gradRows_row151
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 9 := rangeAll_append h7 gradRows_row152
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 10 := rangeAll_append h8 gradRows_row153
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 11 := rangeAll_append h9 gradRows_row154
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 12 := rangeAll_append h10 gradRows_row155
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 13 := rangeAll_append h11 gradRows_row156
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 14 := rangeAll_append h12 gradRows_row157
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 15 := rangeAll_append h13 gradRows_row158
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      144 16 := rangeAll_append h14 gradRows_row159
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
