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
# Rows 16 to 31 of the node test of the gradient of the November eigenfunction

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

* `gradRows_row16` to `gradRows_row31` (one example): one row each.
* `gradRows_block16` (one example): the rows `16` to `31` together.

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

/-- The node test of the row `j = 16` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row16 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 16 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 17` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row17 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 17 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 18` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row18 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 18 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 19` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row19 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 19 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 20` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row20 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 20 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 21` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row21 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 21 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 22` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row22 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 22 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 23` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row23 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 23 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 24` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row24 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 24 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 25` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row25 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 25 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 26` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row26 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 26 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 27` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row27 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 27 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 28` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row28 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 28 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 29` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row29 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 29 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 30` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row30 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 30 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 31` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row31 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 31 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `16 ≤ j < 32` pass. -/
theorem gradRows_block16 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 16 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 2 := rangeAll_append gradRows_row16 gradRows_row17
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 3 := rangeAll_append h1 gradRows_row18
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 4 := rangeAll_append h2 gradRows_row19
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 5 := rangeAll_append h3 gradRows_row20
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 6 := rangeAll_append h4 gradRows_row21
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 7 := rangeAll_append h5 gradRows_row22
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 8 := rangeAll_append h6 gradRows_row23
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 9 := rangeAll_append h7 gradRows_row24
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 10 := rangeAll_append h8 gradRows_row25
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 11 := rangeAll_append h9 gradRows_row26
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 12 := rangeAll_append h10 gradRows_row27
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 13 := rangeAll_append h11 gradRows_row28
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 14 := rangeAll_append h12 gradRows_row29
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 15 := rangeAll_append h13 gradRows_row30
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      16 16 := rangeAll_append h14 gradRows_row31
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
