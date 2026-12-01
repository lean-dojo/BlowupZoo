/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows109
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1840 to 1855 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1744 to 1759 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1840` to `supRows_row1855` (one example): one row each.
* `supRows_block1840` (one example): the rows `1840` to `1855` together.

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

/-- The node test of the row `j = 1840` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1840 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1840 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1841` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1841 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1841 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1842` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1842 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1842 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1843` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1843 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1843 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1844` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1844 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1844 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1845` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1845 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1845 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1846` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1846 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1846 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1847` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1847 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1847 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1848` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1848 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1848 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1849` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1849 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1849 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1850` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1850 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1850 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1851` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1851 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1851 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1852` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1852 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1852 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1853` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1853 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1853 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1854` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1854 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1854 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1855` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1855 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1855 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1840 ≤ j < 1856` pass. -/
theorem supRows_block1840 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1840 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 2 := rangeAll_append supRows_row1840 supRows_row1841
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 3 := rangeAll_append h1 supRows_row1842
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 4 := rangeAll_append h2 supRows_row1843
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 5 := rangeAll_append h3 supRows_row1844
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 6 := rangeAll_append h4 supRows_row1845
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 7 := rangeAll_append h5 supRows_row1846
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 8 := rangeAll_append h6 supRows_row1847
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 9 := rangeAll_append h7 supRows_row1848
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 10 := rangeAll_append h8 supRows_row1849
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 11 := rangeAll_append h9 supRows_row1850
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 12 := rangeAll_append h10 supRows_row1851
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 13 := rangeAll_append h11 supRows_row1852
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 14 := rangeAll_append h12 supRows_row1853
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 15 := rangeAll_append h13 supRows_row1854
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1840 16 := rangeAll_append h14 supRows_row1855
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
