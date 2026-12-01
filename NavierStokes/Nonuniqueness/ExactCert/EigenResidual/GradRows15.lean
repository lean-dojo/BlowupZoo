/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows7
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 240 to 255 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
112 to 127 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row240` to `gradRows_row255` (one example): one row each.
* `gradRows_block240` (one example): the rows `240` to `255` together.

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

/-- The node test of the row `j = 240` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row240 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 240 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 241` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row241 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 241 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 242` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row242 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 242 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 243` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row243 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 243 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 244` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row244 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 244 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 245` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row245 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 245 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 246` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row246 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 246 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 247` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row247 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 247 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 248` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row248 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 248 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 249` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row249 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 249 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 250` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row250 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 250 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 251` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row251 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 251 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 252` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row252 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 252 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 253` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row253 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 253 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 254` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row254 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 254 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 255` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row255 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 255 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `240 ≤ j < 256` pass. -/
theorem gradRows_block240 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 240 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 2 := rangeAll_append gradRows_row240 gradRows_row241
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 3 := rangeAll_append h1 gradRows_row242
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 4 := rangeAll_append h2 gradRows_row243
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 5 := rangeAll_append h3 gradRows_row244
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 6 := rangeAll_append h4 gradRows_row245
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 7 := rangeAll_append h5 gradRows_row246
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 8 := rangeAll_append h6 gradRows_row247
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 9 := rangeAll_append h7 gradRows_row248
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 10 := rangeAll_append h8 gradRows_row249
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 11 := rangeAll_append h9 gradRows_row250
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 12 := rangeAll_append h10 gradRows_row251
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 13 := rangeAll_append h11 gradRows_row252
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 14 := rangeAll_append h12 gradRows_row253
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 15 := rangeAll_append h13 gradRows_row254
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      240 16 := rangeAll_append h14 gradRows_row255
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
