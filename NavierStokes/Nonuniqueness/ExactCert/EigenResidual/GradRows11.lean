/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows3
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 176 to 191 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
48 to 63 only to be built after it: the 8 chains of modules keep the number of tests that run at the
same time at 8.

## Main results

* `gradRows_row176` to `gradRows_row191` (one example): one row each.
* `gradRows_block176` (one example): the rows `176` to `191` together.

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

/-- The node test of the row `j = 176` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row176 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 176 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 177` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row177 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 177 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 178` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row178 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 178 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 179` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row179 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 179 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 180` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row180 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 180 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 181` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row181 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 181 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 182` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row182 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 182 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 183` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row183 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 183 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 184` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row184 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 184 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 185` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row185 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 185 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 186` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row186 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 186 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 187` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row187 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 187 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 188` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row188 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 188 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 189` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row189 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 189 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 190` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row190 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 190 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 191` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row191 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 191 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `176 ≤ j < 192` pass. -/
theorem gradRows_block176 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 176 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 2 := rangeAll_append gradRows_row176 gradRows_row177
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 3 := rangeAll_append h1 gradRows_row178
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 4 := rangeAll_append h2 gradRows_row179
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 5 := rangeAll_append h3 gradRows_row180
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 6 := rangeAll_append h4 gradRows_row181
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 7 := rangeAll_append h5 gradRows_row182
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 8 := rangeAll_append h6 gradRows_row183
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 9 := rangeAll_append h7 gradRows_row184
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 10 := rangeAll_append h8 gradRows_row185
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 11 := rangeAll_append h9 gradRows_row186
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 12 := rangeAll_append h10 gradRows_row187
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 13 := rangeAll_append h11 gradRows_row188
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 14 := rangeAll_append h12 gradRows_row189
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 15 := rangeAll_append h13 gradRows_row190
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      176 16 := rangeAll_append h14 gradRows_row191
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
