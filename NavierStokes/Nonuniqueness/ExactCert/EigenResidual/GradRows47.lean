/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows39
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 752 to 767 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
624 to 639 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row752` to `gradRows_row767` (one example): one row each.
* `gradRows_block752` (one example): the rows `752` to `767` together.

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

/-- The node test of the row `j = 752` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row752 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 752 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 753` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row753 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 753 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 754` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row754 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 754 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 755` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row755 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 755 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 756` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row756 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 756 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 757` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row757 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 757 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 758` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row758 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 758 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 759` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row759 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 759 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 760` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row760 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 760 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 761` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row761 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 761 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 762` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row762 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 762 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 763` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row763 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 763 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 764` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row764 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 764 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 765` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row765 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 765 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 766` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row766 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 766 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 767` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row767 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 767 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `752 ≤ j < 768` pass. -/
theorem gradRows_block752 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 752 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 2 := rangeAll_append gradRows_row752 gradRows_row753
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 3 := rangeAll_append h1 gradRows_row754
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 4 := rangeAll_append h2 gradRows_row755
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 5 := rangeAll_append h3 gradRows_row756
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 6 := rangeAll_append h4 gradRows_row757
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 7 := rangeAll_append h5 gradRows_row758
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 8 := rangeAll_append h6 gradRows_row759
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 9 := rangeAll_append h7 gradRows_row760
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 10 := rangeAll_append h8 gradRows_row761
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 11 := rangeAll_append h9 gradRows_row762
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 12 := rangeAll_append h10 gradRows_row763
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 13 := rangeAll_append h11 gradRows_row764
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 14 := rangeAll_append h12 gradRows_row765
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 15 := rangeAll_append h13 gradRows_row766
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      752 16 := rangeAll_append h14 gradRows_row767
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
