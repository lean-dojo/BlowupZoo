/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows104
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1760 to 1775 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1664 to 1679 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1760` to `supRows_row1775` (one example): one row each.
* `supRows_block1760` (one example): the rows `1760` to `1775` together.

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

/-- The node test of the row `j = 1760` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1760 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1760 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1761` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1761 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1761 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1762` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1762 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1762 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1763` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1763 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1763 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1764` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1764 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1764 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1765` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1765 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1765 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1766` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1766 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1766 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1767` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1767 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1767 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1768` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1768 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1768 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1769` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1769 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1769 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1770` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1770 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1770 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1771` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1771 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1771 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1772` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1772 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1772 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1773` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1773 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1773 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1774` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1774 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1774 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1775` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1775 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1775 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1760 ≤ j < 1776` pass. -/
theorem supRows_block1760 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1760 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 2 := rangeAll_append supRows_row1760 supRows_row1761
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 3 := rangeAll_append h1 supRows_row1762
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 4 := rangeAll_append h2 supRows_row1763
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 5 := rangeAll_append h3 supRows_row1764
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 6 := rangeAll_append h4 supRows_row1765
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 7 := rangeAll_append h5 supRows_row1766
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 8 := rangeAll_append h6 supRows_row1767
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 9 := rangeAll_append h7 supRows_row1768
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 10 := rangeAll_append h8 supRows_row1769
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 11 := rangeAll_append h9 supRows_row1770
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 12 := rangeAll_append h10 supRows_row1771
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 13 := rangeAll_append h11 supRows_row1772
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 14 := rangeAll_append h12 supRows_row1773
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 15 := rangeAll_append h13 supRows_row1774
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1760 16 := rangeAll_append h14 supRows_row1775
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
