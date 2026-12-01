/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows76
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1312 to 1327 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1216 to 1231 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1312` to `supRows_row1327` (one example): one row each.
* `supRows_block1312` (one example): the rows `1312` to `1327` together.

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

/-- The node test of the row `j = 1312` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1312 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1312 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1313` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1313 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1313 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1314` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1314 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1314 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1315` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1315 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1315 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1316` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1316 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1316 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1317` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1317 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1317 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1318` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1318 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1318 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1319` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1319 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1319 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1320` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1320 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1320 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1321` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1321 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1321 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1322` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1322 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1322 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1323` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1323 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1323 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1324` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1324 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1324 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1325` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1325 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1325 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1326` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1326 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1326 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1327` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1327 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1327 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1312 ≤ j < 1328` pass. -/
theorem supRows_block1312 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1312 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 2 := rangeAll_append supRows_row1312 supRows_row1313
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 3 := rangeAll_append h1 supRows_row1314
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 4 := rangeAll_append h2 supRows_row1315
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 5 := rangeAll_append h3 supRows_row1316
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 6 := rangeAll_append h4 supRows_row1317
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 7 := rangeAll_append h5 supRows_row1318
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 8 := rangeAll_append h6 supRows_row1319
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 9 := rangeAll_append h7 supRows_row1320
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 10 := rangeAll_append h8 supRows_row1321
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 11 := rangeAll_append h9 supRows_row1322
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 12 := rangeAll_append h10 supRows_row1323
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 13 := rangeAll_append h11 supRows_row1324
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 14 := rangeAll_append h12 supRows_row1325
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 15 := rangeAll_append h13 supRows_row1326
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1312 16 := rangeAll_append h14 supRows_row1327
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
