/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows99
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1712 to 1727 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1584 to 1599 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1712` to `gradRows_row1727` (one example): one row each.
* `gradRows_block1712` (one example): the rows `1712` to `1727` together.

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

/-- The node test of the row `j = 1712` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1712 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1712 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1713` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1713 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1713 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1714` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1714 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1714 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1715` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1715 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1715 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1716` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1716 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1716 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1717` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1717 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1717 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1718` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1718 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1718 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1719` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1719 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1719 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1720` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1720 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1720 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1721` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1721 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1721 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1722` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1722 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1722 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1723` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1723 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1723 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1724` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1724 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1724 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1725` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1725 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1725 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1726` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1726 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1726 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1727` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1727 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1727 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1712 ≤ j < 1728` pass. -/
theorem gradRows_block1712 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1712 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 2 := rangeAll_append gradRows_row1712 gradRows_row1713
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 3 := rangeAll_append h1 gradRows_row1714
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 4 := rangeAll_append h2 gradRows_row1715
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 5 := rangeAll_append h3 gradRows_row1716
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 6 := rangeAll_append h4 gradRows_row1717
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 7 := rangeAll_append h5 gradRows_row1718
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 8 := rangeAll_append h6 gradRows_row1719
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 9 := rangeAll_append h7 gradRows_row1720
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 10 := rangeAll_append h8 gradRows_row1721
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 11 := rangeAll_append h9 gradRows_row1722
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 12 := rangeAll_append h10 gradRows_row1723
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 13 := rangeAll_append h11 gradRows_row1724
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 14 := rangeAll_append h12 gradRows_row1725
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 15 := rangeAll_append h13 gradRows_row1726
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1712 16 := rangeAll_append h14 gradRows_row1727
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
