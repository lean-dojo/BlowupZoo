/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows2
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 160 to 175 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
32 to 47 only to be built after it: the 8 chains of modules keep the number of tests that run at the
same time at 8.

## Main results

* `gradRows_row160` to `gradRows_row175` (one example): one row each.
* `gradRows_block160` (one example): the rows `160` to `175` together.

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

/-- The node test of the row `j = 160` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row160 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 160 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 161` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row161 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 161 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 162` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row162 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 162 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 163` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row163 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 163 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 164` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row164 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 164 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 165` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row165 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 165 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 166` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row166 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 166 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 167` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row167 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 167 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 168` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row168 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 168 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 169` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row169 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 169 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 170` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row170 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 170 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 171` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row171 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 171 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 172` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row172 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 172 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 173` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row173 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 173 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 174` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row174 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 174 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 175` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row175 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 175 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `160 ≤ j < 176` pass. -/
theorem gradRows_block160 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 160 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 2 := rangeAll_append gradRows_row160 gradRows_row161
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 3 := rangeAll_append h1 gradRows_row162
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 4 := rangeAll_append h2 gradRows_row163
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 5 := rangeAll_append h3 gradRows_row164
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 6 := rangeAll_append h4 gradRows_row165
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 7 := rangeAll_append h5 gradRows_row166
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 8 := rangeAll_append h6 gradRows_row167
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 9 := rangeAll_append h7 gradRows_row168
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 10 := rangeAll_append h8 gradRows_row169
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 11 := rangeAll_append h9 gradRows_row170
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 12 := rangeAll_append h10 gradRows_row171
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 13 := rangeAll_append h11 gradRows_row172
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 14 := rangeAll_append h12 gradRows_row173
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 15 := rangeAll_append h13 gradRows_row174
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      160 16 := rangeAll_append h14 gradRows_row175
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
