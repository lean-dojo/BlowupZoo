/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows92
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1568 to 1583 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1472 to 1487 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1568` to `supRows_row1583` (one example): one row each.
* `supRows_block1568` (one example): the rows `1568` to `1583` together.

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

/-- The node test of the row `j = 1568` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1568 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1568 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1569` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1569 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1569 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1570` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1570 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1570 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1571` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1571 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1571 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1572` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1572 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1572 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1573` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1573 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1573 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1574` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1574 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1574 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1575` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1575 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1575 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1576` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1576 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1576 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1577` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1577 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1577 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1578` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1578 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1578 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1579` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1579 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1579 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1580` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1580 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1580 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1581` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1581 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1581 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1582` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1582 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1582 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1583` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1583 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1583 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1568 ≤ j < 1584` pass. -/
theorem supRows_block1568 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1568 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 2 := rangeAll_append supRows_row1568 supRows_row1569
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 3 := rangeAll_append h1 supRows_row1570
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 4 := rangeAll_append h2 supRows_row1571
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 5 := rangeAll_append h3 supRows_row1572
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 6 := rangeAll_append h4 supRows_row1573
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 7 := rangeAll_append h5 supRows_row1574
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 8 := rangeAll_append h6 supRows_row1575
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 9 := rangeAll_append h7 supRows_row1576
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 10 := rangeAll_append h8 supRows_row1577
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 11 := rangeAll_append h9 supRows_row1578
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 12 := rangeAll_append h10 supRows_row1579
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 13 := rangeAll_append h11 supRows_row1580
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 14 := rangeAll_append h12 supRows_row1581
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 15 := rangeAll_append h13 supRows_row1582
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1568 16 := rangeAll_append h14 supRows_row1583
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
