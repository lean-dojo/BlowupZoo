/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows95
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1616 to 1631 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1520 to 1535 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1616` to `supRows_row1631` (one example): one row each.
* `supRows_block1616` (one example): the rows `1616` to `1631` together.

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

/-- The node test of the row `j = 1616` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1616 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1616 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1617` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1617 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1617 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1618` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1618 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1618 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1619` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1619 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1619 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1620` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1620 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1620 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1621` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1621 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1621 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1622` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1622 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1622 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1623` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1623 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1623 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1624` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1624 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1624 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1625` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1625 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1625 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1626` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1626 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1626 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1627` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1627 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1627 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1628` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1628 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1628 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1629` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1629 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1629 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1630` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1630 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1630 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1631` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1631 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1631 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1616 ≤ j < 1632` pass. -/
theorem supRows_block1616 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1616 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 2 := rangeAll_append supRows_row1616 supRows_row1617
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 3 := rangeAll_append h1 supRows_row1618
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 4 := rangeAll_append h2 supRows_row1619
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 5 := rangeAll_append h3 supRows_row1620
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 6 := rangeAll_append h4 supRows_row1621
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 7 := rangeAll_append h5 supRows_row1622
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 8 := rangeAll_append h6 supRows_row1623
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 9 := rangeAll_append h7 supRows_row1624
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 10 := rangeAll_append h8 supRows_row1625
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 11 := rangeAll_append h9 supRows_row1626
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 12 := rangeAll_append h10 supRows_row1627
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 13 := rangeAll_append h11 supRows_row1628
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 14 := rangeAll_append h12 supRows_row1629
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 15 := rangeAll_append h13 supRows_row1630
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1616 16 := rangeAll_append h14 supRows_row1631
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
