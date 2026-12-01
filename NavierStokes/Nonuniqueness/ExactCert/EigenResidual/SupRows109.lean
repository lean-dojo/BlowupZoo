/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows103
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1744 to 1759 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1648 to 1663 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1744` to `supRows_row1759` (one example): one row each.
* `supRows_block1744` (one example): the rows `1744` to `1759` together.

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

/-- The node test of the row `j = 1744` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1744 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1744 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1745` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1745 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1745 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1746` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1746 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1746 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1747` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1747 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1747 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1748` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1748 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1748 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1749` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1749 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1749 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1750` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1750 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1750 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1751` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1751 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1751 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1752` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1752 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1752 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1753` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1753 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1753 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1754` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1754 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1754 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1755` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1755 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1755 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1756` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1756 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1756 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1757` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1757 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1757 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1758` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1758 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1758 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1759` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1759 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1759 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1744 ≤ j < 1760` pass. -/
theorem supRows_block1744 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1744 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 2 := rangeAll_append supRows_row1744 supRows_row1745
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 3 := rangeAll_append h1 supRows_row1746
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 4 := rangeAll_append h2 supRows_row1747
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 5 := rangeAll_append h3 supRows_row1748
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 6 := rangeAll_append h4 supRows_row1749
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 7 := rangeAll_append h5 supRows_row1750
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 8 := rangeAll_append h6 supRows_row1751
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 9 := rangeAll_append h7 supRows_row1752
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 10 := rangeAll_append h8 supRows_row1753
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 11 := rangeAll_append h9 supRows_row1754
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 12 := rangeAll_append h10 supRows_row1755
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 13 := rangeAll_append h11 supRows_row1756
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 14 := rangeAll_append h12 supRows_row1757
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 15 := rangeAll_append h13 supRows_row1758
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1744 16 := rangeAll_append h14 supRows_row1759
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
