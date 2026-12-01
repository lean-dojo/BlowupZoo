/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows111
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1872 to 1887 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1776 to 1791 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1872` to `supRows_row1887` (one example): one row each.
* `supRows_block1872` (one example): the rows `1872` to `1887` together.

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

/-- The node test of the row `j = 1872` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1872 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1872 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1873` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1873 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1873 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1874` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1874 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1874 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1875` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1875 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1875 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1876` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1876 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1876 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1877` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1877 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1877 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1878` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1878 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1878 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1879` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1879 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1879 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1880` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1880 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1880 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1881` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1881 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1881 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1882` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1882 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1882 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1883` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1883 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1883 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1884` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1884 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1884 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1885` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1885 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1885 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1886` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1886 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1886 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1887` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1887 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1887 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1872 ≤ j < 1888` pass. -/
theorem supRows_block1872 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1872 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 2 := rangeAll_append supRows_row1872 supRows_row1873
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 3 := rangeAll_append h1 supRows_row1874
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 4 := rangeAll_append h2 supRows_row1875
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 5 := rangeAll_append h3 supRows_row1876
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 6 := rangeAll_append h4 supRows_row1877
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 7 := rangeAll_append h5 supRows_row1878
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 8 := rangeAll_append h6 supRows_row1879
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 9 := rangeAll_append h7 supRows_row1880
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 10 := rangeAll_append h8 supRows_row1881
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 11 := rangeAll_append h9 supRows_row1882
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 12 := rangeAll_append h10 supRows_row1883
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 13 := rangeAll_append h11 supRows_row1884
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 14 := rangeAll_append h12 supRows_row1885
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 15 := rangeAll_append h13 supRows_row1886
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1872 16 := rangeAll_append h14 supRows_row1887
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
