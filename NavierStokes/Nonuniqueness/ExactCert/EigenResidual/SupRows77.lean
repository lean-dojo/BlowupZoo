/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows71
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1232 to 1247 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1136 to 1151 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1232` to `supRows_row1247` (one example): one row each.
* `supRows_block1232` (one example): the rows `1232` to `1247` together.

## Relations

The test is `supRowCheckAt` of `EigenResidual.SupProgram`. The row checks of (4.66) have the same
form of modules (`Rows*`). `EigenResidual.SupRows` joins the blocks, and `EigenResidual.SupNode`
says what a passing test gives.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The node test of the row `j = 1232` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1232 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1232 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1233` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1233 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1233 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1234` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1234 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1234 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1235` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1235 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1235 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1236` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1236 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1236 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1237` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1237 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1237 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1238` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1238 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1238 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1239` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1239 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1239 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1240` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1240 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1240 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1241` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1241 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1241 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1242` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1242 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1242 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1243` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1243 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1243 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1244` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1244 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1244 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1245` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1245 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1245 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1246` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1246 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1246 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1247` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1247 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1247 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1232 ≤ j < 1248` pass. -/
theorem supRows_block1232 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1232 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 2 := rangeAll_append supRows_row1232 supRows_row1233
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 3 := rangeAll_append h1 supRows_row1234
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 4 := rangeAll_append h2 supRows_row1235
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 5 := rangeAll_append h3 supRows_row1236
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 6 := rangeAll_append h4 supRows_row1237
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 7 := rangeAll_append h5 supRows_row1238
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 8 := rangeAll_append h6 supRows_row1239
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 9 := rangeAll_append h7 supRows_row1240
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 10 := rangeAll_append h8 supRows_row1241
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 11 := rangeAll_append h9 supRows_row1242
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 12 := rangeAll_append h10 supRows_row1243
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 13 := rangeAll_append h11 supRows_row1244
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 14 := rangeAll_append h12 supRows_row1245
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 15 := rangeAll_append h13 supRows_row1246
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1232 16 := rangeAll_append h14 supRows_row1247
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
