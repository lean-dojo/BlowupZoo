/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows106
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1824 to 1839 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1696 to 1711 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1824` to `gradRows_row1839` (one example): one row each.
* `gradRows_block1824` (one example): the rows `1824` to `1839` together.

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

/-- The node test of the row `j = 1824` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1824 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1824 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1825` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1825 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1825 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1826` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1826 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1826 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1827` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1827 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1827 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1828` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1828 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1828 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1829` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1829 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1829 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1830` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1830 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1830 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1831` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1831 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1831 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1832` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1832 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1832 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1833` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1833 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1833 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1834` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1834 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1834 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1835` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1835 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1835 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1836` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1836 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1836 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1837` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1837 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1837 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1838` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1838 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1838 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1839` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1839 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1839 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1824 ≤ j < 1840` pass. -/
theorem gradRows_block1824 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1824 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 2 := rangeAll_append gradRows_row1824 gradRows_row1825
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 3 := rangeAll_append h1 gradRows_row1826
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 4 := rangeAll_append h2 gradRows_row1827
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 5 := rangeAll_append h3 gradRows_row1828
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 6 := rangeAll_append h4 gradRows_row1829
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 7 := rangeAll_append h5 gradRows_row1830
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 8 := rangeAll_append h6 gradRows_row1831
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 9 := rangeAll_append h7 gradRows_row1832
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 10 := rangeAll_append h8 gradRows_row1833
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 11 := rangeAll_append h9 gradRows_row1834
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 12 := rangeAll_append h10 gradRows_row1835
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 13 := rangeAll_append h11 gradRows_row1836
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 14 := rangeAll_append h12 gradRows_row1837
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 15 := rangeAll_append h13 gradRows_row1838
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1824 16 := rangeAll_append h14 gradRows_row1839
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
