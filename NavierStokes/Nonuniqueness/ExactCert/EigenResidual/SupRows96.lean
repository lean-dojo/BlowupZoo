/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows90
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1536 to 1551 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1440 to 1455 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1536` to `supRows_row1551` (one example): one row each.
* `supRows_block1536` (one example): the rows `1536` to `1551` together.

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

/-- The node test of the row `j = 1536` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1536 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1536 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1537` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1537 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1537 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1538` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1538 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1538 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1539` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1539 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1539 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1540` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1540 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1540 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1541` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1541 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1541 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1542` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1542 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1542 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1543` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1543 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1543 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1544` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1544 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1544 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1545` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1545 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1545 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1546` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1546 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1546 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1547` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1547 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1547 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1548` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1548 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1548 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1549` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1549 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1549 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1550` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1550 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1550 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1551` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1551 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1551 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1536 ≤ j < 1552` pass. -/
theorem supRows_block1536 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1536 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 2 := rangeAll_append supRows_row1536 supRows_row1537
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 3 := rangeAll_append h1 supRows_row1538
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 4 := rangeAll_append h2 supRows_row1539
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 5 := rangeAll_append h3 supRows_row1540
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 6 := rangeAll_append h4 supRows_row1541
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 7 := rangeAll_append h5 supRows_row1542
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 8 := rangeAll_append h6 supRows_row1543
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 9 := rangeAll_append h7 supRows_row1544
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 10 := rangeAll_append h8 supRows_row1545
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 11 := rangeAll_append h9 supRows_row1546
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 12 := rangeAll_append h10 supRows_row1547
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 13 := rangeAll_append h11 supRows_row1548
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 14 := rangeAll_append h12 supRows_row1549
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 15 := rangeAll_append h13 supRows_row1550
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1536 16 := rangeAll_append h14 supRows_row1551
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
