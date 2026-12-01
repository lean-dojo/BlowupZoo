/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows102
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1760 to 1775 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1632 to 1647 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1760` to `gradRows_row1775` (one example): one row each.
* `gradRows_block1760` (one example): the rows `1760` to `1775` together.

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

/-- The node test of the row `j = 1760` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1760 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1760 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1761` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1761 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1761 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1762` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1762 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1762 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1763` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1763 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1763 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1764` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1764 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1764 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1765` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1765 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1765 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1766` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1766 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1766 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1767` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1767 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1767 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1768` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1768 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1768 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1769` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1769 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1769 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1770` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1770 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1770 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1771` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1771 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1771 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1772` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1772 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1772 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1773` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1773 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1773 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1774` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1774 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1774 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1775` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1775 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1775 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1760 ≤ j < 1776` pass. -/
theorem gradRows_block1760 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1760 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 2 := rangeAll_append gradRows_row1760 gradRows_row1761
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 3 := rangeAll_append h1 gradRows_row1762
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 4 := rangeAll_append h2 gradRows_row1763
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 5 := rangeAll_append h3 gradRows_row1764
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 6 := rangeAll_append h4 gradRows_row1765
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 7 := rangeAll_append h5 gradRows_row1766
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 8 := rangeAll_append h6 gradRows_row1767
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 9 := rangeAll_append h7 gradRows_row1768
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 10 := rangeAll_append h8 gradRows_row1769
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 11 := rangeAll_append h9 gradRows_row1770
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 12 := rangeAll_append h10 gradRows_row1771
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 13 := rangeAll_append h11 gradRows_row1772
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 14 := rangeAll_append h12 gradRows_row1773
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 15 := rangeAll_append h13 gradRows_row1774
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1760 16 := rangeAll_append h14 gradRows_row1775
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
