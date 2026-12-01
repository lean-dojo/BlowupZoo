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
# Rows 64 to 79 of the node test of the gradient of the November eigenfunction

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

* `gradRows_row64` to `gradRows_row79` (one example): one row each.
* `gradRows_block64` (one example): the rows `64` to `79` together.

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

/-- The node test of the row `j = 64` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row64 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 64 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 65` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row65 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 65 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 66` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row66 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 66 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 67` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row67 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 67 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 68` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row68 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 68 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 69` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row69 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 69 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 70` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row70 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 70 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 71` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row71 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 71 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 72` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row72 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 72 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 73` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row73 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 73 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 74` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row74 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 74 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 75` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row75 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 75 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 76` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row76 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 76 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 77` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row77 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 77 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 78` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row78 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 78 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 79` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row79 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 79 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `64 ≤ j < 80` pass. -/
theorem gradRows_block64 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 64 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 2 := rangeAll_append gradRows_row64 gradRows_row65
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 3 := rangeAll_append h1 gradRows_row66
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 4 := rangeAll_append h2 gradRows_row67
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 5 := rangeAll_append h3 gradRows_row68
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 6 := rangeAll_append h4 gradRows_row69
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 7 := rangeAll_append h5 gradRows_row70
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 8 := rangeAll_append h6 gradRows_row71
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 9 := rangeAll_append h7 gradRows_row72
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 10 := rangeAll_append h8 gradRows_row73
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 11 := rangeAll_append h9 gradRows_row74
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 12 := rangeAll_append h10 gradRows_row75
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 13 := rangeAll_append h11 gradRows_row76
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 14 := rangeAll_append h12 gradRows_row77
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 15 := rangeAll_append h13 gradRows_row78
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      64 16 := rangeAll_append h14 gradRows_row79
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
