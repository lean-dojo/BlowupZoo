/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows4
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 192 to 207 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
64 to 79 only to be built after it: the 8 chains of modules keep the number of tests that run at the
same time at 8.

## Main results

* `gradRows_row192` to `gradRows_row207` (one example): one row each.
* `gradRows_block192` (one example): the rows `192` to `207` together.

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

/-- The node test of the row `j = 192` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row192 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 192 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 193` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row193 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 193 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 194` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row194 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 194 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 195` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row195 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 195 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 196` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row196 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 196 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 197` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row197 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 197 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 198` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row198 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 198 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 199` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row199 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 199 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 200` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row200 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 200 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 201` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row201 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 201 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 202` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row202 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 202 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 203` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row203 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 203 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 204` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row204 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 204 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 205` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row205 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 205 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 206` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row206 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 206 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 207` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row207 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 207 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `192 ≤ j < 208` pass. -/
theorem gradRows_block192 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 192 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 2 := rangeAll_append gradRows_row192 gradRows_row193
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 3 := rangeAll_append h1 gradRows_row194
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 4 := rangeAll_append h2 gradRows_row195
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 5 := rangeAll_append h3 gradRows_row196
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 6 := rangeAll_append h4 gradRows_row197
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 7 := rangeAll_append h5 gradRows_row198
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 8 := rangeAll_append h6 gradRows_row199
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 9 := rangeAll_append h7 gradRows_row200
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 10 := rangeAll_append h8 gradRows_row201
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 11 := rangeAll_append h9 gradRows_row202
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 12 := rangeAll_append h10 gradRows_row203
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 13 := rangeAll_append h11 gradRows_row204
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 14 := rangeAll_append h12 gradRows_row205
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 15 := rangeAll_append h13 gradRows_row206
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      192 16 := rangeAll_append h14 gradRows_row207
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
