/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows100
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1728 to 1743 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1600 to 1615 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1728` to `gradRows_row1743` (one example): one row each.
* `gradRows_block1728` (one example): the rows `1728` to `1743` together.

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

/-- The node test of the row `j = 1728` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1728 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1728 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1729` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1729 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1729 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1730` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1730 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1730 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1731` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1731 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1731 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1732` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1732 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1732 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1733` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1733 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1733 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1734` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1734 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1734 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1735` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1735 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1735 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1736` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1736 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1736 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1737` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1737 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1737 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1738` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1738 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1738 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1739` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1739 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1739 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1740` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1740 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1740 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1741` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1741 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1741 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1742` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1742 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1742 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1743` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1743 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1743 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1728 ≤ j < 1744` pass. -/
theorem gradRows_block1728 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1728 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 2 := rangeAll_append gradRows_row1728 gradRows_row1729
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 3 := rangeAll_append h1 gradRows_row1730
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 4 := rangeAll_append h2 gradRows_row1731
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 5 := rangeAll_append h3 gradRows_row1732
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 6 := rangeAll_append h4 gradRows_row1733
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 7 := rangeAll_append h5 gradRows_row1734
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 8 := rangeAll_append h6 gradRows_row1735
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 9 := rangeAll_append h7 gradRows_row1736
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 10 := rangeAll_append h8 gradRows_row1737
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 11 := rangeAll_append h9 gradRows_row1738
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 12 := rangeAll_append h10 gradRows_row1739
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 13 := rangeAll_append h11 gradRows_row1740
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 14 := rangeAll_append h12 gradRows_row1741
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 15 := rangeAll_append h13 gradRows_row1742
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1728 16 := rangeAll_append h14 gradRows_row1743
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
