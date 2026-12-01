/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows105
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1808 to 1823 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1680 to 1695 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1808` to `gradRows_row1823` (one example): one row each.
* `gradRows_block1808` (one example): the rows `1808` to `1823` together.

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

/-- The node test of the row `j = 1808` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1808 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1808 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1809` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1809 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1809 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1810` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1810 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1810 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1811` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1811 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1811 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1812` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1812 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1812 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1813` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1813 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1813 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1814` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1814 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1814 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1815` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1815 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1815 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1816` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1816 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1816 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1817` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1817 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1817 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1818` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1818 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1818 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1819` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1819 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1819 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1820` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1820 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1820 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1821` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1821 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1821 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1822` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1822 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1822 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1823` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1823 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1823 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1808 ≤ j < 1824` pass. -/
theorem gradRows_block1808 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1808 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 2 := rangeAll_append gradRows_row1808 gradRows_row1809
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 3 := rangeAll_append h1 gradRows_row1810
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 4 := rangeAll_append h2 gradRows_row1811
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 5 := rangeAll_append h3 gradRows_row1812
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 6 := rangeAll_append h4 gradRows_row1813
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 7 := rangeAll_append h5 gradRows_row1814
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 8 := rangeAll_append h6 gradRows_row1815
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 9 := rangeAll_append h7 gradRows_row1816
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 10 := rangeAll_append h8 gradRows_row1817
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 11 := rangeAll_append h9 gradRows_row1818
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 12 := rangeAll_append h10 gradRows_row1819
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 13 := rangeAll_append h11 gradRows_row1820
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 14 := rangeAll_append h12 gradRows_row1821
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 15 := rangeAll_append h13 gradRows_row1822
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1808 16 := rangeAll_append h14 gradRows_row1823
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
