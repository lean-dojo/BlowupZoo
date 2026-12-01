/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows43
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 816 to 831 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
688 to 703 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row816` to `gradRows_row831` (one example): one row each.
* `gradRows_block816` (one example): the rows `816` to `831` together.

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

/-- The node test of the row `j = 816` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row816 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 816 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 817` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row817 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 817 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 818` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row818 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 818 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 819` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row819 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 819 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 820` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row820 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 820 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 821` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row821 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 821 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 822` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row822 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 822 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 823` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row823 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 823 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 824` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row824 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 824 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 825` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row825 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 825 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 826` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row826 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 826 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 827` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row827 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 827 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 828` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row828 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 828 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 829` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row829 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 829 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 830` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row830 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 830 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 831` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row831 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 831 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `816 ≤ j < 832` pass. -/
theorem gradRows_block816 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 816 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 2 := rangeAll_append gradRows_row816 gradRows_row817
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 3 := rangeAll_append h1 gradRows_row818
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 4 := rangeAll_append h2 gradRows_row819
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 5 := rangeAll_append h3 gradRows_row820
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 6 := rangeAll_append h4 gradRows_row821
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 7 := rangeAll_append h5 gradRows_row822
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 8 := rangeAll_append h6 gradRows_row823
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 9 := rangeAll_append h7 gradRows_row824
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 10 := rangeAll_append h8 gradRows_row825
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 11 := rangeAll_append h9 gradRows_row826
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 12 := rangeAll_append h10 gradRows_row827
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 13 := rangeAll_append h11 gradRows_row828
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 14 := rangeAll_append h12 gradRows_row829
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 15 := rangeAll_append h13 gradRows_row830
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      816 16 := rangeAll_append h14 gradRows_row831
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
