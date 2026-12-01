/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows47
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 880 to 895 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
752 to 767 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row880` to `gradRows_row895` (one example): one row each.
* `gradRows_block880` (one example): the rows `880` to `895` together.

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

/-- The node test of the row `j = 880` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row880 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 880 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 881` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row881 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 881 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 882` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row882 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 882 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 883` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row883 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 883 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 884` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row884 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 884 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 885` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row885 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 885 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 886` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row886 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 886 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 887` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row887 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 887 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 888` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row888 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 888 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 889` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row889 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 889 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 890` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row890 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 890 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 891` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row891 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 891 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 892` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row892 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 892 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 893` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row893 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 893 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 894` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row894 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 894 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 895` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row895 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 895 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `880 ≤ j < 896` pass. -/
theorem gradRows_block880 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 880 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 2 := rangeAll_append gradRows_row880 gradRows_row881
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 3 := rangeAll_append h1 gradRows_row882
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 4 := rangeAll_append h2 gradRows_row883
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 5 := rangeAll_append h3 gradRows_row884
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 6 := rangeAll_append h4 gradRows_row885
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 7 := rangeAll_append h5 gradRows_row886
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 8 := rangeAll_append h6 gradRows_row887
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 9 := rangeAll_append h7 gradRows_row888
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 10 := rangeAll_append h8 gradRows_row889
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 11 := rangeAll_append h9 gradRows_row890
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 12 := rangeAll_append h10 gradRows_row891
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 13 := rangeAll_append h11 gradRows_row892
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 14 := rangeAll_append h12 gradRows_row893
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 15 := rangeAll_append h13 gradRows_row894
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      880 16 := rangeAll_append h14 gradRows_row895
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
