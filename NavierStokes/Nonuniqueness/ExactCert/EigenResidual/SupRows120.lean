/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows114
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1920 to 1935 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1824 to 1839 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1920` to `supRows_row1935` (one example): one row each.
* `supRows_block1920` (one example): the rows `1920` to `1935` together.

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

/-- The node test of the row `j = 1920` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1920 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1920 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1921` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1921 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1921 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1922` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1922 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1922 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1923` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1923 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1923 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1924` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1924 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1924 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1925` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1925 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1925 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1926` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1926 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1926 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1927` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1927 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1927 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1928` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1928 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1928 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1929` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1929 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1929 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1930` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1930 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1930 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1931` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1931 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1931 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1932` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1932 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1932 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1933` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1933 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1933 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1934` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1934 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1934 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1935` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1935 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1935 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1920 ≤ j < 1936` pass. -/
theorem supRows_block1920 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1920 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 2 := rangeAll_append supRows_row1920 supRows_row1921
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 3 := rangeAll_append h1 supRows_row1922
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 4 := rangeAll_append h2 supRows_row1923
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 5 := rangeAll_append h3 supRows_row1924
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 6 := rangeAll_append h4 supRows_row1925
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 7 := rangeAll_append h5 supRows_row1926
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 8 := rangeAll_append h6 supRows_row1927
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 9 := rangeAll_append h7 supRows_row1928
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 10 := rangeAll_append h8 supRows_row1929
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 11 := rangeAll_append h9 supRows_row1930
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 12 := rangeAll_append h10 supRows_row1931
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 13 := rangeAll_append h11 supRows_row1932
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 14 := rangeAll_append h12 supRows_row1933
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 15 := rangeAll_append h13 supRows_row1934
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1920 16 := rangeAll_append h14 supRows_row1935
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
