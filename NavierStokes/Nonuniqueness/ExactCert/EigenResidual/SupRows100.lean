/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows94
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1600 to 1615 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1504 to 1519 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1600` to `supRows_row1615` (one example): one row each.
* `supRows_block1600` (one example): the rows `1600` to `1615` together.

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

/-- The node test of the row `j = 1600` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1600 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1600 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1601` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1601 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1601 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1602` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1602 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1602 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1603` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1603 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1603 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1604` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1604 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1604 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1605` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1605 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1605 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1606` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1606 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1606 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1607` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1607 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1607 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1608` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1608 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1608 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1609` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1609 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1609 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1610` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1610 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1610 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1611` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1611 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1611 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1612` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1612 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1612 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1613` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1613 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1613 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1614` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1614 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1614 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1615` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1615 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1615 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1600 ≤ j < 1616` pass. -/
theorem supRows_block1600 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1600 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 2 := rangeAll_append supRows_row1600 supRows_row1601
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 3 := rangeAll_append h1 supRows_row1602
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 4 := rangeAll_append h2 supRows_row1603
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 5 := rangeAll_append h3 supRows_row1604
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 6 := rangeAll_append h4 supRows_row1605
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 7 := rangeAll_append h5 supRows_row1606
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 8 := rangeAll_append h6 supRows_row1607
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 9 := rangeAll_append h7 supRows_row1608
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 10 := rangeAll_append h8 supRows_row1609
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 11 := rangeAll_append h9 supRows_row1610
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 12 := rangeAll_append h10 supRows_row1611
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 13 := rangeAll_append h11 supRows_row1612
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 14 := rangeAll_append h12 supRows_row1613
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 15 := rangeAll_append h13 supRows_row1614
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1600 16 := rangeAll_append h14 supRows_row1615
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
