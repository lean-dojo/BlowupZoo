/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows72
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1248 to 1263 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1152 to 1167 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1248` to `supRows_row1263` (one example): one row each.
* `supRows_block1248` (one example): the rows `1248` to `1263` together.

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

/-- The node test of the row `j = 1248` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1248 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1248 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1249` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1249 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1249 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1250` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1250 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1250 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1251` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1251 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1251 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1252` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1252 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1252 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1253` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1253 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1253 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1254` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1254 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1254 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1255` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1255 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1255 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1256` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1256 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1256 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1257` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1257 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1257 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1258` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1258 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1258 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1259` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1259 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1259 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1260` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1260 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1260 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1261` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1261 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1261 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1262` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1262 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1262 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1263` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1263 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1263 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1248 ≤ j < 1264` pass. -/
theorem supRows_block1248 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1248 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 2 := rangeAll_append supRows_row1248 supRows_row1249
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 3 := rangeAll_append h1 supRows_row1250
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 4 := rangeAll_append h2 supRows_row1251
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 5 := rangeAll_append h3 supRows_row1252
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 6 := rangeAll_append h4 supRows_row1253
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 7 := rangeAll_append h5 supRows_row1254
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 8 := rangeAll_append h6 supRows_row1255
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 9 := rangeAll_append h7 supRows_row1256
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 10 := rangeAll_append h8 supRows_row1257
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 11 := rangeAll_append h9 supRows_row1258
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 12 := rangeAll_append h10 supRows_row1259
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 13 := rangeAll_append h11 supRows_row1260
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 14 := rangeAll_append h12 supRows_row1261
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 15 := rangeAll_append h13 supRows_row1262
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1248 16 := rangeAll_append h14 supRows_row1263
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
