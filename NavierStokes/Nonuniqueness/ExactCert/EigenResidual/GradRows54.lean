/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows46
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 864 to 879 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
736 to 751 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row864` to `gradRows_row879` (one example): one row each.
* `gradRows_block864` (one example): the rows `864` to `879` together.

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

/-- The node test of the row `j = 864` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row864 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 864 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 865` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row865 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 865 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 866` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row866 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 866 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 867` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row867 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 867 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 868` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row868 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 868 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 869` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row869 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 869 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 870` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row870 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 870 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 871` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row871 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 871 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 872` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row872 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 872 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 873` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row873 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 873 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 874` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row874 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 874 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 875` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row875 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 875 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 876` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row876 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 876 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 877` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row877 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 877 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 878` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row878 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 878 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 879` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row879 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 879 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `864 ≤ j < 880` pass. -/
theorem gradRows_block864 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 864 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 2 := rangeAll_append gradRows_row864 gradRows_row865
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 3 := rangeAll_append h1 gradRows_row866
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 4 := rangeAll_append h2 gradRows_row867
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 5 := rangeAll_append h3 gradRows_row868
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 6 := rangeAll_append h4 gradRows_row869
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 7 := rangeAll_append h5 gradRows_row870
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 8 := rangeAll_append h6 gradRows_row871
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 9 := rangeAll_append h7 gradRows_row872
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 10 := rangeAll_append h8 gradRows_row873
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 11 := rangeAll_append h9 gradRows_row874
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 12 := rangeAll_append h10 gradRows_row875
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 13 := rangeAll_append h11 gradRows_row876
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 14 := rangeAll_append h12 gradRows_row877
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 15 := rangeAll_append h13 gradRows_row878
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      864 16 := rangeAll_append h14 gradRows_row879
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
