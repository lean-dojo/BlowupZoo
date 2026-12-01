/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows69
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1200 to 1215 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1104 to 1119 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1200` to `supRows_row1215` (one example): one row each.
* `supRows_block1200` (one example): the rows `1200` to `1215` together.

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

/-- The node test of the row `j = 1200` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1200 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1200 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1201` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1201 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1201 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1202` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1202 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1202 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1203` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1203 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1203 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1204` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1204 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1204 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1205` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1205 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1205 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1206` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1206 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1206 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1207` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1207 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1207 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1208` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1208 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1208 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1209` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1209 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1209 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1210` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1210 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1210 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1211` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1211 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1211 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1212` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1212 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1212 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1213` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1213 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1213 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1214` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1214 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1214 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1215` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1215 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1215 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1200 ≤ j < 1216` pass. -/
theorem supRows_block1200 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1200 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 2 := rangeAll_append supRows_row1200 supRows_row1201
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 3 := rangeAll_append h1 supRows_row1202
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 4 := rangeAll_append h2 supRows_row1203
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 5 := rangeAll_append h3 supRows_row1204
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 6 := rangeAll_append h4 supRows_row1205
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 7 := rangeAll_append h5 supRows_row1206
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 8 := rangeAll_append h6 supRows_row1207
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 9 := rangeAll_append h7 supRows_row1208
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 10 := rangeAll_append h8 supRows_row1209
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 11 := rangeAll_append h9 supRows_row1210
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 12 := rangeAll_append h10 supRows_row1211
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 13 := rangeAll_append h11 supRows_row1212
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 14 := rangeAll_append h12 supRows_row1213
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 15 := rangeAll_append h13 supRows_row1214
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1200 16 := rangeAll_append h14 supRows_row1215
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
