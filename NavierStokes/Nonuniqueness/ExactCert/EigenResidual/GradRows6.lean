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
# Rows 96 to 111 of the node test of the gradient of the November eigenfunction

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

* `gradRows_row96` to `gradRows_row111` (one example): one row each.
* `gradRows_block96` (one example): the rows `96` to `111` together.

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

/-- The node test of the row `j = 96` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row96 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 96 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 97` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row97 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 97 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 98` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row98 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 98 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 99` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row99 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 99 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 100` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row100 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 100 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 101` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row101 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 101 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 102` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row102 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 102 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 103` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row103 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 103 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 104` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row104 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 104 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 105` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row105 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 105 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 106` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row106 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 106 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 107` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row107 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 107 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 108` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row108 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 108 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 109` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row109 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 109 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 110` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row110 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 110 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 111` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row111 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 111 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `96 ≤ j < 112` pass. -/
theorem gradRows_block96 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 96 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 2 := rangeAll_append gradRows_row96 gradRows_row97
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 3 := rangeAll_append h1 gradRows_row98
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 4 := rangeAll_append h2 gradRows_row99
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 5 := rangeAll_append h3 gradRows_row100
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 6 := rangeAll_append h4 gradRows_row101
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 7 := rangeAll_append h5 gradRows_row102
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 8 := rangeAll_append h6 gradRows_row103
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 9 := rangeAll_append h7 gradRows_row104
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 10 := rangeAll_append h8 gradRows_row105
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 11 := rangeAll_append h9 gradRows_row106
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 12 := rangeAll_append h10 gradRows_row107
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 13 := rangeAll_append h11 gradRows_row108
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 14 := rangeAll_append h12 gradRows_row109
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 15 := rangeAll_append h13 gradRows_row110
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      96 16 := rangeAll_append h14 gradRows_row111
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
