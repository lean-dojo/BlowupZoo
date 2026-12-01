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
# Rows 112 to 127 of the node test of the gradient of the November eigenfunction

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

* `gradRows_row112` to `gradRows_row127` (one example): one row each.
* `gradRows_block112` (one example): the rows `112` to `127` together.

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

/-- The node test of the row `j = 112` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row112 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 112 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 113` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row113 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 113 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 114` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row114 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 114 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 115` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row115 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 115 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 116` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row116 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 116 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 117` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row117 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 117 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 118` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row118 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 118 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 119` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row119 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 119 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 120` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row120 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 120 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 121` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row121 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 121 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 122` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row122 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 122 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 123` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row123 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 123 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 124` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row124 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 124 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 125` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row125 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 125 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 126` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row126 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 126 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 127` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row127 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 127 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `112 ≤ j < 128` pass. -/
theorem gradRows_block112 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 112 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 2 := rangeAll_append gradRows_row112 gradRows_row113
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 3 := rangeAll_append h1 gradRows_row114
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 4 := rangeAll_append h2 gradRows_row115
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 5 := rangeAll_append h3 gradRows_row116
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 6 := rangeAll_append h4 gradRows_row117
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 7 := rangeAll_append h5 gradRows_row118
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 8 := rangeAll_append h6 gradRows_row119
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 9 := rangeAll_append h7 gradRows_row120
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 10 := rangeAll_append h8 gradRows_row121
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 11 := rangeAll_append h9 gradRows_row122
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 12 := rangeAll_append h10 gradRows_row123
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 13 := rangeAll_append h11 gradRows_row124
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 14 := rangeAll_append h12 gradRows_row125
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 15 := rangeAll_append h13 gradRows_row126
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      112 16 := rangeAll_append h14 gradRows_row127
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
