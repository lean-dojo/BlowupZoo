/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows45
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 848 to 863 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
720 to 735 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row848` to `gradRows_row863` (one example): one row each.
* `gradRows_block848` (one example): the rows `848` to `863` together.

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

/-- The node test of the row `j = 848` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row848 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 848 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 849` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row849 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 849 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 850` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row850 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 850 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 851` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row851 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 851 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 852` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row852 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 852 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 853` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row853 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 853 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 854` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row854 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 854 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 855` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row855 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 855 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 856` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row856 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 856 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 857` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row857 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 857 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 858` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row858 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 858 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 859` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row859 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 859 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 860` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row860 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 860 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 861` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row861 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 861 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 862` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row862 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 862 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 863` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row863 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 863 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `848 ≤ j < 864` pass. -/
theorem gradRows_block848 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 848 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 2 := rangeAll_append gradRows_row848 gradRows_row849
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 3 := rangeAll_append h1 gradRows_row850
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 4 := rangeAll_append h2 gradRows_row851
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 5 := rangeAll_append h3 gradRows_row852
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 6 := rangeAll_append h4 gradRows_row853
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 7 := rangeAll_append h5 gradRows_row854
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 8 := rangeAll_append h6 gradRows_row855
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 9 := rangeAll_append h7 gradRows_row856
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 10 := rangeAll_append h8 gradRows_row857
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 11 := rangeAll_append h9 gradRows_row858
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 12 := rangeAll_append h10 gradRows_row859
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 13 := rangeAll_append h11 gradRows_row860
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 14 := rangeAll_append h12 gradRows_row861
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 15 := rangeAll_append h13 gradRows_row862
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      848 16 := rangeAll_append h14 gradRows_row863
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
