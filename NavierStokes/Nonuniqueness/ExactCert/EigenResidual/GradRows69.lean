/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows61
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1104 to 1119 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
976 to 991 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1104` to `gradRows_row1119` (one example): one row each.
* `gradRows_block1104` (one example): the rows `1104` to `1119` together.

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

/-- The node test of the row `j = 1104` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1104 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1104 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1105` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1105 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1105 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1106` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1106 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1106 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1107` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1107 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1107 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1108` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1108 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1108 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1109` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1109 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1109 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1110` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1110 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1110 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1111` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1111 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1111 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1112` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1112 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1112 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1113` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1113 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1113 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1114` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1114 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1114 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1115` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1115 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1115 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1116` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1116 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1116 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1117` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1117 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1117 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1118` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1118 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1118 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1119` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1119 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1119 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1104 ≤ j < 1120` pass. -/
theorem gradRows_block1104 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1104 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 2 := rangeAll_append gradRows_row1104 gradRows_row1105
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 3 := rangeAll_append h1 gradRows_row1106
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 4 := rangeAll_append h2 gradRows_row1107
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 5 := rangeAll_append h3 gradRows_row1108
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 6 := rangeAll_append h4 gradRows_row1109
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 7 := rangeAll_append h5 gradRows_row1110
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 8 := rangeAll_append h6 gradRows_row1111
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 9 := rangeAll_append h7 gradRows_row1112
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 10 := rangeAll_append h8 gradRows_row1113
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 11 := rangeAll_append h9 gradRows_row1114
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 12 := rangeAll_append h10 gradRows_row1115
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 13 := rangeAll_append h11 gradRows_row1116
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 14 := rangeAll_append h12 gradRows_row1117
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 15 := rangeAll_append h13 gradRows_row1118
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1104 16 := rangeAll_append h14 gradRows_row1119
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
