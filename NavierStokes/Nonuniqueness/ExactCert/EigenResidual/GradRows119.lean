/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows111
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1904 to 1919 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1776 to 1791 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1904` to `gradRows_row1919` (one example): one row each.
* `gradRows_block1904` (one example): the rows `1904` to `1919` together.

## Relations

The test is `gradRowCheckAt` of `EigenResidual.GradProgram`. The row checks of (4.66) and the node
tests of (4.68) have the same form of modules (`Rows*`, `SupRows*`). `EigenResidual.GradRows` joins
the blocks, and `EigenResidual.GradNode` says what a passing test gives.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The node test of the row `j = 1904` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1904 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1904 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1905` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1905 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1905 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1906` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1906 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1906 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1907` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1907 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1907 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1908` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1908 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1908 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1909` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1909 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1909 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1910` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1910 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1910 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1911` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1911 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1911 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1912` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1912 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1912 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1913` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1913 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1913 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1914` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1914 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1914 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1915` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1915 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1915 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1916` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1916 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1916 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1917` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1917 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1917 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1918` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1918 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1918 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1919` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1919 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1919 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1904 ≤ j < 1920` pass. -/
theorem gradRows_block1904 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1904 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 2 := rangeAll_append gradRows_row1904 gradRows_row1905
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 3 := rangeAll_append h1 gradRows_row1906
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 4 := rangeAll_append h2 gradRows_row1907
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 5 := rangeAll_append h3 gradRows_row1908
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 6 := rangeAll_append h4 gradRows_row1909
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 7 := rangeAll_append h5 gradRows_row1910
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 8 := rangeAll_append h6 gradRows_row1911
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 9 := rangeAll_append h7 gradRows_row1912
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 10 := rangeAll_append h8 gradRows_row1913
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 11 := rangeAll_append h9 gradRows_row1914
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 12 := rangeAll_append h10 gradRows_row1915
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 13 := rangeAll_append h11 gradRows_row1916
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 14 := rangeAll_append h12 gradRows_row1917
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 15 := rangeAll_append h13 gradRows_row1918
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1904 16 := rangeAll_append h14 gradRows_row1919
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
