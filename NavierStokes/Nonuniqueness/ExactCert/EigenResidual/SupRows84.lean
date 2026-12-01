/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows78
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1344 to 1359 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1248 to 1263 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1344` to `supRows_row1359` (one example): one row each.
* `supRows_block1344` (one example): the rows `1344` to `1359` together.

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

/-- The node test of the row `j = 1344` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1344 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1344 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1345` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1345 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1345 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1346` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1346 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1346 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1347` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1347 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1347 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1348` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1348 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1348 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1349` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1349 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1349 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1350` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1350 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1350 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1351` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1351 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1351 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1352` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1352 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1352 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1353` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1353 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1353 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1354` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1354 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1354 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1355` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1355 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1355 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1356` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1356 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1356 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1357` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1357 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1357 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1358` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1358 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1358 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1359` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1359 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1359 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1344 ≤ j < 1360` pass. -/
theorem supRows_block1344 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1344 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 2 := rangeAll_append supRows_row1344 supRows_row1345
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 3 := rangeAll_append h1 supRows_row1346
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 4 := rangeAll_append h2 supRows_row1347
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 5 := rangeAll_append h3 supRows_row1348
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 6 := rangeAll_append h4 supRows_row1349
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 7 := rangeAll_append h5 supRows_row1350
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 8 := rangeAll_append h6 supRows_row1351
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 9 := rangeAll_append h7 supRows_row1352
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 10 := rangeAll_append h8 supRows_row1353
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 11 := rangeAll_append h9 supRows_row1354
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 12 := rangeAll_append h10 supRows_row1355
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 13 := rangeAll_append h11 supRows_row1356
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 14 := rangeAll_append h12 supRows_row1357
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 15 := rangeAll_append h13 supRows_row1358
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1344 16 := rangeAll_append h14 supRows_row1359
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
