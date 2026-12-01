/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows107
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1840 to 1855 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1712 to 1727 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1840` to `gradRows_row1855` (one example): one row each.
* `gradRows_block1840` (one example): the rows `1840` to `1855` together.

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

/-- The node test of the row `j = 1840` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1840 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1840 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1841` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1841 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1841 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1842` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1842 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1842 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1843` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1843 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1843 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1844` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1844 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1844 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1845` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1845 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1845 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1846` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1846 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1846 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1847` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1847 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1847 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1848` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1848 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1848 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1849` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1849 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1849 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1850` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1850 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1850 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1851` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1851 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1851 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1852` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1852 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1852 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1853` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1853 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1853 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1854` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1854 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1854 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1855` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1855 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1855 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1840 ≤ j < 1856` pass. -/
theorem gradRows_block1840 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1840 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 2 := rangeAll_append gradRows_row1840 gradRows_row1841
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 3 := rangeAll_append h1 gradRows_row1842
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 4 := rangeAll_append h2 gradRows_row1843
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 5 := rangeAll_append h3 gradRows_row1844
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 6 := rangeAll_append h4 gradRows_row1845
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 7 := rangeAll_append h5 gradRows_row1846
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 8 := rangeAll_append h6 gradRows_row1847
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 9 := rangeAll_append h7 gradRows_row1848
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 10 := rangeAll_append h8 gradRows_row1849
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 11 := rangeAll_append h9 gradRows_row1850
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 12 := rangeAll_append h10 gradRows_row1851
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 13 := rangeAll_append h11 gradRows_row1852
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 14 := rangeAll_append h12 gradRows_row1853
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 15 := rangeAll_append h13 gradRows_row1854
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1840 16 := rangeAll_append h14 gradRows_row1855
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
