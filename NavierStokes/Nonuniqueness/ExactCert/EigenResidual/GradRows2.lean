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
# Rows 32 to 47 of the node test of the gradient of the November eigenfunction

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

* `gradRows_row32` to `gradRows_row47` (one example): one row each.
* `gradRows_block32` (one example): the rows `32` to `47` together.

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

/-- The node test of the row `j = 32` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row32 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 32 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 33` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row33 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 33 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 34` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row34 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 34 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 35` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row35 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 35 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 36` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row36 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 36 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 37` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row37 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 37 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 38` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row38 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 38 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 39` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row39 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 39 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 40` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row40 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 40 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 41` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row41 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 41 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 42` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row42 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 42 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 43` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row43 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 43 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 44` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row44 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 44 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 45` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row45 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 45 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 46` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row46 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 46 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 47` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row47 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 47 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `32 ≤ j < 48` pass. -/
theorem gradRows_block32 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 32 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 2 := rangeAll_append gradRows_row32 gradRows_row33
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 3 := rangeAll_append h1 gradRows_row34
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 4 := rangeAll_append h2 gradRows_row35
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 5 := rangeAll_append h3 gradRows_row36
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 6 := rangeAll_append h4 gradRows_row37
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 7 := rangeAll_append h5 gradRows_row38
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 8 := rangeAll_append h6 gradRows_row39
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 9 := rangeAll_append h7 gradRows_row40
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 10 := rangeAll_append h8 gradRows_row41
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 11 := rangeAll_append h9 gradRows_row42
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 12 := rangeAll_append h10 gradRows_row43
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 13 := rangeAll_append h11 gradRows_row44
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 14 := rangeAll_append h12 gradRows_row45
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 15 := rangeAll_append h13 gradRows_row46
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      32 16 := rangeAll_append h14 gradRows_row47
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
