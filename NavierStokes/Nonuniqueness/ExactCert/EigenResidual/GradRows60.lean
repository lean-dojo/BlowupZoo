/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows52
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 960 to 975 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
832 to 847 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row960` to `gradRows_row975` (one example): one row each.
* `gradRows_block960` (one example): the rows `960` to `975` together.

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

/-- The node test of the row `j = 960` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row960 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 960 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 961` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row961 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 961 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 962` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row962 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 962 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 963` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row963 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 963 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 964` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row964 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 964 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 965` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row965 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 965 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 966` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row966 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 966 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 967` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row967 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 967 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 968` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row968 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 968 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 969` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row969 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 969 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 970` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row970 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 970 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 971` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row971 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 971 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 972` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row972 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 972 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 973` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row973 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 973 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 974` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row974 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 974 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 975` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row975 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 975 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `960 ≤ j < 976` pass. -/
theorem gradRows_block960 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 960 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 2 := rangeAll_append gradRows_row960 gradRows_row961
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 3 := rangeAll_append h1 gradRows_row962
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 4 := rangeAll_append h2 gradRows_row963
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 5 := rangeAll_append h3 gradRows_row964
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 6 := rangeAll_append h4 gradRows_row965
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 7 := rangeAll_append h5 gradRows_row966
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 8 := rangeAll_append h6 gradRows_row967
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 9 := rangeAll_append h7 gradRows_row968
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 10 := rangeAll_append h8 gradRows_row969
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 11 := rangeAll_append h9 gradRows_row970
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 12 := rangeAll_append h10 gradRows_row971
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 13 := rangeAll_append h11 gradRows_row972
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 14 := rangeAll_append h12 gradRows_row973
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 15 := rangeAll_append h13 gradRows_row974
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      960 16 := rangeAll_append h14 gradRows_row975
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
