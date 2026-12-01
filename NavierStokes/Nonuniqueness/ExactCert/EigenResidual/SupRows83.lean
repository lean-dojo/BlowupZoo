/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows77
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1328 to 1343 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1232 to 1247 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1328` to `supRows_row1343` (one example): one row each.
* `supRows_block1328` (one example): the rows `1328` to `1343` together.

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

/-- The node test of the row `j = 1328` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1328 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1328 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1329` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1329 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1329 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1330` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1330 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1330 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1331` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1331 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1331 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1332` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1332 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1332 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1333` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1333 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1333 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1334` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1334 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1334 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1335` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1335 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1335 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1336` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1336 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1336 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1337` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1337 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1337 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1338` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1338 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1338 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1339` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1339 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1339 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1340` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1340 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1340 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1341` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1341 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1341 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1342` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1342 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1342 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1343` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1343 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1343 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1328 ≤ j < 1344` pass. -/
theorem supRows_block1328 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1328 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 2 := rangeAll_append supRows_row1328 supRows_row1329
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 3 := rangeAll_append h1 supRows_row1330
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 4 := rangeAll_append h2 supRows_row1331
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 5 := rangeAll_append h3 supRows_row1332
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 6 := rangeAll_append h4 supRows_row1333
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 7 := rangeAll_append h5 supRows_row1334
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 8 := rangeAll_append h6 supRows_row1335
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 9 := rangeAll_append h7 supRows_row1336
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 10 := rangeAll_append h8 supRows_row1337
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 11 := rangeAll_append h9 supRows_row1338
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 12 := rangeAll_append h10 supRows_row1339
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 13 := rangeAll_append h11 supRows_row1340
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 14 := rangeAll_append h12 supRows_row1341
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 15 := rangeAll_append h13 supRows_row1342
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1328 16 := rangeAll_append h14 supRows_row1343
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
