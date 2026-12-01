/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows5
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 208 to 223 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
80 to 95 only to be built after it: the 8 chains of modules keep the number of tests that run at the
same time at 8.

## Main results

* `gradRows_row208` to `gradRows_row223` (one example): one row each.
* `gradRows_block208` (one example): the rows `208` to `223` together.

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

/-- The node test of the row `j = 208` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row208 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 208 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 209` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row209 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 209 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 210` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row210 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 210 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 211` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row211 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 211 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 212` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row212 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 212 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 213` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row213 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 213 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 214` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row214 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 214 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 215` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row215 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 215 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 216` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row216 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 216 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 217` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row217 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 217 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 218` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row218 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 218 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 219` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row219 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 219 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 220` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row220 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 220 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 221` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row221 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 221 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 222` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row222 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 222 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 223` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row223 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 223 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `208 ≤ j < 224` pass. -/
theorem gradRows_block208 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 208 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 2 := rangeAll_append gradRows_row208 gradRows_row209
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 3 := rangeAll_append h1 gradRows_row210
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 4 := rangeAll_append h2 gradRows_row211
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 5 := rangeAll_append h3 gradRows_row212
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 6 := rangeAll_append h4 gradRows_row213
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 7 := rangeAll_append h5 gradRows_row214
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 8 := rangeAll_append h6 gradRows_row215
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 9 := rangeAll_append h7 gradRows_row216
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 10 := rangeAll_append h8 gradRows_row217
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 11 := rangeAll_append h9 gradRows_row218
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 12 := rangeAll_append h10 gradRows_row219
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 13 := rangeAll_append h11 gradRows_row220
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 14 := rangeAll_append h12 gradRows_row221
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 15 := rangeAll_append h13 gradRows_row222
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      208 16 := rangeAll_append h14 gradRows_row223
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
