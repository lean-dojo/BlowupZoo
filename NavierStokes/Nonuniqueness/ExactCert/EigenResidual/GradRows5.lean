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
# Rows 80 to 95 of the node test of the gradient of the November eigenfunction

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

* `gradRows_row80` to `gradRows_row95` (one example): one row each.
* `gradRows_block80` (one example): the rows `80` to `95` together.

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

/-- The node test of the row `j = 80` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row80 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 80 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 81` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row81 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 81 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 82` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row82 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 82 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 83` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row83 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 83 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 84` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row84 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 84 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 85` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row85 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 85 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 86` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row86 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 86 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 87` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row87 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 87 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 88` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row88 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 88 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 89` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row89 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 89 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 90` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row90 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 90 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 91` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row91 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 91 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 92` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row92 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 92 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 93` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row93 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 93 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 94` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row94 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 94 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 95` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row95 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 95 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `80 ≤ j < 96` pass. -/
theorem gradRows_block80 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 80 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 2 := rangeAll_append gradRows_row80 gradRows_row81
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 3 := rangeAll_append h1 gradRows_row82
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 4 := rangeAll_append h2 gradRows_row83
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 5 := rangeAll_append h3 gradRows_row84
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 6 := rangeAll_append h4 gradRows_row85
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 7 := rangeAll_append h5 gradRows_row86
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 8 := rangeAll_append h6 gradRows_row87
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 9 := rangeAll_append h7 gradRows_row88
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 10 := rangeAll_append h8 gradRows_row89
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 11 := rangeAll_append h9 gradRows_row90
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 12 := rangeAll_append h10 gradRows_row91
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 13 := rangeAll_append h11 gradRows_row92
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 14 := rangeAll_append h12 gradRows_row93
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 15 := rangeAll_append h13 gradRows_row94
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      80 16 := rangeAll_append h14 gradRows_row95
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
