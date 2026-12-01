/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows67
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1200 to 1215 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1072 to 1087 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1200` to `gradRows_row1215` (one example): one row each.
* `gradRows_block1200` (one example): the rows `1200` to `1215` together.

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

/-- The node test of the row `j = 1200` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1200 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1200 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1201` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1201 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1201 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1202` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1202 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1202 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1203` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1203 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1203 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1204` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1204 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1204 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1205` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1205 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1205 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1206` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1206 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1206 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1207` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1207 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1207 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1208` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1208 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1208 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1209` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1209 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1209 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1210` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1210 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1210 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1211` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1211 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1211 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1212` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1212 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1212 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1213` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1213 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1213 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1214` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1214 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1214 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1215` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1215 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1215 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1200 ≤ j < 1216` pass. -/
theorem gradRows_block1200 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1200 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 2 := rangeAll_append gradRows_row1200 gradRows_row1201
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 3 := rangeAll_append h1 gradRows_row1202
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 4 := rangeAll_append h2 gradRows_row1203
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 5 := rangeAll_append h3 gradRows_row1204
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 6 := rangeAll_append h4 gradRows_row1205
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 7 := rangeAll_append h5 gradRows_row1206
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 8 := rangeAll_append h6 gradRows_row1207
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 9 := rangeAll_append h7 gradRows_row1208
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 10 := rangeAll_append h8 gradRows_row1209
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 11 := rangeAll_append h9 gradRows_row1210
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 12 := rangeAll_append h10 gradRows_row1211
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 13 := rangeAll_append h11 gradRows_row1212
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 14 := rangeAll_append h12 gradRows_row1213
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 15 := rangeAll_append h13 gradRows_row1214
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1200 16 := rangeAll_append h14 gradRows_row1215
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
