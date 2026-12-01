/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows113
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1904 to 1919 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1808 to 1823 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1904` to `supRows_row1919` (one example): one row each.
* `supRows_block1904` (one example): the rows `1904` to `1919` together.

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

/-- The node test of the row `j = 1904` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1904 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1904 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1905` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1905 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1905 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1906` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1906 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1906 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1907` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1907 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1907 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1908` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1908 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1908 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1909` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1909 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1909 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1910` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1910 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1910 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1911` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1911 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1911 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1912` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1912 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1912 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1913` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1913 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1913 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1914` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1914 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1914 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1915` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1915 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1915 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1916` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1916 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1916 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1917` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1917 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1917 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1918` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1918 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1918 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1919` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1919 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1919 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1904 ≤ j < 1920` pass. -/
theorem supRows_block1904 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1904 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 2 := rangeAll_append supRows_row1904 supRows_row1905
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 3 := rangeAll_append h1 supRows_row1906
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 4 := rangeAll_append h2 supRows_row1907
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 5 := rangeAll_append h3 supRows_row1908
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 6 := rangeAll_append h4 supRows_row1909
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 7 := rangeAll_append h5 supRows_row1910
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 8 := rangeAll_append h6 supRows_row1911
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 9 := rangeAll_append h7 supRows_row1912
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 10 := rangeAll_append h8 supRows_row1913
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 11 := rangeAll_append h9 supRows_row1914
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 12 := rangeAll_append h10 supRows_row1915
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 13 := rangeAll_append h11 supRows_row1916
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 14 := rangeAll_append h12 supRows_row1917
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 15 := rangeAll_append h13 supRows_row1918
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1904 16 := rangeAll_append h14 supRows_row1919
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
