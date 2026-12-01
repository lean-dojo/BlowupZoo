/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows56
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1024 to 1039 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
896 to 911 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1024` to `gradRows_row1039` (one example): one row each.
* `gradRows_block1024` (one example): the rows `1024` to `1039` together.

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

/-- The node test of the row `j = 1024` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1024 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1024 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1025` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1025 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1025 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1026` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1026 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1026 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1027` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1027 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1027 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1028` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1028 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1028 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1029` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1029 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1029 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1030` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1030 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1030 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1031` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1031 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1031 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1032` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1032 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1032 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1033` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1033 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1033 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1034` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1034 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1034 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1035` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1035 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1035 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1036` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1036 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1036 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1037` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1037 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1037 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1038` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1038 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1038 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1039` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1039 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1039 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1024 ≤ j < 1040` pass. -/
theorem gradRows_block1024 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1024 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 2 := rangeAll_append gradRows_row1024 gradRows_row1025
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 3 := rangeAll_append h1 gradRows_row1026
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 4 := rangeAll_append h2 gradRows_row1027
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 5 := rangeAll_append h3 gradRows_row1028
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 6 := rangeAll_append h4 gradRows_row1029
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 7 := rangeAll_append h5 gradRows_row1030
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 8 := rangeAll_append h6 gradRows_row1031
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 9 := rangeAll_append h7 gradRows_row1032
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 10 := rangeAll_append h8 gradRows_row1033
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 11 := rangeAll_append h9 gradRows_row1034
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 12 := rangeAll_append h10 gradRows_row1035
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 13 := rangeAll_append h11 gradRows_row1036
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 14 := rangeAll_append h12 gradRows_row1037
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 15 := rangeAll_append h13 gradRows_row1038
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1024 16 := rangeAll_append h14 gradRows_row1039
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
