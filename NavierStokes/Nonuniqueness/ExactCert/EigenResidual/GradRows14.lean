/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows6
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 224 to 239 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
96 to 111 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row224` to `gradRows_row239` (one example): one row each.
* `gradRows_block224` (one example): the rows `224` to `239` together.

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

/-- The node test of the row `j = 224` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row224 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 224 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 225` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row225 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 225 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 226` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row226 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 226 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 227` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row227 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 227 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 228` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row228 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 228 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 229` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row229 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 229 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 230` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row230 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 230 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 231` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row231 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 231 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 232` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row232 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 232 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 233` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row233 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 233 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 234` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row234 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 234 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 235` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row235 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 235 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 236` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row236 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 236 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 237` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row237 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 237 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 238` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row238 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 238 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 239` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row239 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 239 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `224 ≤ j < 240` pass. -/
theorem gradRows_block224 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 224 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 2 := rangeAll_append gradRows_row224 gradRows_row225
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 3 := rangeAll_append h1 gradRows_row226
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 4 := rangeAll_append h2 gradRows_row227
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 5 := rangeAll_append h3 gradRows_row228
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 6 := rangeAll_append h4 gradRows_row229
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 7 := rangeAll_append h5 gradRows_row230
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 8 := rangeAll_append h6 gradRows_row231
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 9 := rangeAll_append h7 gradRows_row232
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 10 := rangeAll_append h8 gradRows_row233
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 11 := rangeAll_append h9 gradRows_row234
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 12 := rangeAll_append h10 gradRows_row235
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 13 := rangeAll_append h11 gradRows_row236
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 14 := rangeAll_append h12 gradRows_row237
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 15 := rangeAll_append h13 gradRows_row238
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      224 16 := rangeAll_append h14 gradRows_row239
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
