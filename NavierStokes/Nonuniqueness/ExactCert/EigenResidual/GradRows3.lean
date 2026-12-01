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
# Rows 48 to 63 of the node test of the gradient of the November eigenfunction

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

* `gradRows_row48` to `gradRows_row63` (one example): one row each.
* `gradRows_block48` (one example): the rows `48` to `63` together.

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

/-- The node test of the row `j = 48` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row48 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 48 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 49` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row49 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 49 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 50` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row50 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 50 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 51` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row51 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 51 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 52` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row52 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 52 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 53` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row53 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 53 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 54` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row54 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 54 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 55` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row55 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 55 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 56` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row56 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 56 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 57` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row57 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 57 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 58` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row58 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 58 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 59` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row59 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 59 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 60` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row60 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 60 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 61` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row61 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 61 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 62` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row62 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 62 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 63` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row63 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 63 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `48 ≤ j < 64` pass. -/
theorem gradRows_block48 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 48 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 2 := rangeAll_append gradRows_row48 gradRows_row49
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 3 := rangeAll_append h1 gradRows_row50
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 4 := rangeAll_append h2 gradRows_row51
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 5 := rangeAll_append h3 gradRows_row52
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 6 := rangeAll_append h4 gradRows_row53
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 7 := rangeAll_append h5 gradRows_row54
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 8 := rangeAll_append h6 gradRows_row55
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 9 := rangeAll_append h7 gradRows_row56
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 10 := rangeAll_append h8 gradRows_row57
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 11 := rangeAll_append h9 gradRows_row58
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 12 := rangeAll_append h10 gradRows_row59
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 13 := rangeAll_append h11 gradRows_row60
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 14 := rangeAll_append h12 gradRows_row61
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 15 := rangeAll_append h13 gradRows_row62
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      48 16 := rangeAll_append h14 gradRows_row63
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
