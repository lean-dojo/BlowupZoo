/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 0 to 15 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. The modules of the rows form 8 chains by
their imports, and this one starts a chain.

## Main results

* `gradRows_row0` to `gradRows_row15` (one example): one row each.
* `gradRows_block0` (one example): the rows `0` to `15` together.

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

/-- The node test of the row `j = 0` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row0 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 0 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row2 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 2 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 3` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row3 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 3 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 4` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row4 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 4 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 5` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row5 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 5 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 6` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row6 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 6 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 7` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row7 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 7 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 8` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row8 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 8 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 9` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row9 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 9 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 10` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row10 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 10 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 11` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row11 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 11 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 12` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row12 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 12 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 13` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row13 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 13 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 14` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row14 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 14 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 15` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row15 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 15 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `0 ≤ j < 16` pass. -/
theorem gradRows_block0 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 0 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 2 := rangeAll_append gradRows_row0 gradRows_row1
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 3 := rangeAll_append h1 gradRows_row2
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 4 := rangeAll_append h2 gradRows_row3
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 5 := rangeAll_append h3 gradRows_row4
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 6 := rangeAll_append h4 gradRows_row5
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 7 := rangeAll_append h5 gradRows_row6
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 8 := rangeAll_append h6 gradRows_row7
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 9 := rangeAll_append h7 gradRows_row8
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 10 := rangeAll_append h8 gradRows_row9
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 11 := rangeAll_append h9 gradRows_row10
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 12 := rangeAll_append h10 gradRows_row11
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 13 := rangeAll_append h11 gradRows_row12
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 14 := rangeAll_append h12 gradRows_row13
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 15 := rangeAll_append h13 gradRows_row14
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      0 16 := rangeAll_append h14 gradRows_row15
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
