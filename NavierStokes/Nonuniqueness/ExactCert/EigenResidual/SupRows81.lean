/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows75
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1296 to 1311 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1200 to 1215 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1296` to `supRows_row1311` (one example): one row each.
* `supRows_block1296` (one example): the rows `1296` to `1311` together.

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

/-- The node test of the row `j = 1296` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1296 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1296 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1297` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1297 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1297 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1298` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1298 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1298 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1299` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1299 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1299 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1300` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1300 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1300 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1301` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1301 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1301 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1302` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1302 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1302 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1303` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1303 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1303 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1304` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1304 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1304 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1305` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1305 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1305 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1306` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1306 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1306 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1307` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1307 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1307 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1308` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1308 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1308 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1309` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1309 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1309 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1310` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1310 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1310 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1311` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1311 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1311 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1296 ≤ j < 1312` pass. -/
theorem supRows_block1296 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1296 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 2 := rangeAll_append supRows_row1296 supRows_row1297
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 3 := rangeAll_append h1 supRows_row1298
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 4 := rangeAll_append h2 supRows_row1299
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 5 := rangeAll_append h3 supRows_row1300
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 6 := rangeAll_append h4 supRows_row1301
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 7 := rangeAll_append h5 supRows_row1302
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 8 := rangeAll_append h6 supRows_row1303
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 9 := rangeAll_append h7 supRows_row1304
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 10 := rangeAll_append h8 supRows_row1305
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 11 := rangeAll_append h9 supRows_row1306
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 12 := rangeAll_append h10 supRows_row1307
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 13 := rangeAll_append h11 supRows_row1308
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 14 := rangeAll_append h12 supRows_row1309
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 15 := rangeAll_append h13 supRows_row1310
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1296 16 := rangeAll_append h14 supRows_row1311
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
