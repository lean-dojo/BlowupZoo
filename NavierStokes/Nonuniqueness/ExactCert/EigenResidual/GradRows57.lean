/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows49
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 912 to 927 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
784 to 799 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row912` to `gradRows_row927` (one example): one row each.
* `gradRows_block912` (one example): the rows `912` to `927` together.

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

/-- The node test of the row `j = 912` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row912 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 912 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 913` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row913 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 913 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 914` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row914 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 914 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 915` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row915 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 915 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 916` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row916 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 916 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 917` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row917 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 917 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 918` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row918 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 918 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 919` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row919 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 919 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 920` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row920 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 920 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 921` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row921 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 921 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 922` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row922 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 922 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 923` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row923 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 923 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 924` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row924 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 924 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 925` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row925 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 925 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 926` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row926 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 926 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 927` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row927 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 927 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `912 ≤ j < 928` pass. -/
theorem gradRows_block912 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 912 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 2 := rangeAll_append gradRows_row912 gradRows_row913
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 3 := rangeAll_append h1 gradRows_row914
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 4 := rangeAll_append h2 gradRows_row915
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 5 := rangeAll_append h3 gradRows_row916
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 6 := rangeAll_append h4 gradRows_row917
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 7 := rangeAll_append h5 gradRows_row918
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 8 := rangeAll_append h6 gradRows_row919
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 9 := rangeAll_append h7 gradRows_row920
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 10 := rangeAll_append h8 gradRows_row921
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 11 := rangeAll_append h9 gradRows_row922
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 12 := rangeAll_append h10 gradRows_row923
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 13 := rangeAll_append h11 gradRows_row924
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 14 := rangeAll_append h12 gradRows_row925
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 15 := rangeAll_append h13 gradRows_row926
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      912 16 := rangeAll_append h14 gradRows_row927
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
