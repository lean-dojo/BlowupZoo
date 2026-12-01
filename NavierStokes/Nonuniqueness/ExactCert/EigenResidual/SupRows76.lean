/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows70
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1216 to 1231 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1120 to 1135 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1216` to `supRows_row1231` (one example): one row each.
* `supRows_block1216` (one example): the rows `1216` to `1231` together.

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

/-- The node test of the row `j = 1216` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1216 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1216 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1217` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1217 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1217 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1218` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1218 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1218 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1219` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1219 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1219 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1220` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1220 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1220 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1221` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1221 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1221 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1222` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1222 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1222 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1223` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1223 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1223 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1224` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1224 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1224 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1225` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1225 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1225 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1226` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1226 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1226 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1227` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1227 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1227 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1228` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1228 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1228 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1229` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1229 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1229 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1230` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1230 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1230 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1231` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1231 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1231 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1216 ≤ j < 1232` pass. -/
theorem supRows_block1216 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1216 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 2 := rangeAll_append supRows_row1216 supRows_row1217
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 3 := rangeAll_append h1 supRows_row1218
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 4 := rangeAll_append h2 supRows_row1219
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 5 := rangeAll_append h3 supRows_row1220
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 6 := rangeAll_append h4 supRows_row1221
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 7 := rangeAll_append h5 supRows_row1222
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 8 := rangeAll_append h6 supRows_row1223
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 9 := rangeAll_append h7 supRows_row1224
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 10 := rangeAll_append h8 supRows_row1225
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 11 := rangeAll_append h9 supRows_row1226
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 12 := rangeAll_append h10 supRows_row1227
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 13 := rangeAll_append h11 supRows_row1228
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 14 := rangeAll_append h12 supRows_row1229
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 15 := rangeAll_append h13 supRows_row1230
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1216 16 := rangeAll_append h14 supRows_row1231
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
