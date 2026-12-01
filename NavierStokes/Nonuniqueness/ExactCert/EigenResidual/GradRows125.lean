/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows117
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 2000 to 2008 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1872 to 1887 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row2000` to `gradRows_row2008` (one example): one row each.
* `gradRows_block2000` (one example): the rows `2000` to `2008` together.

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

/-- The node test of the row `j = 2000` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row2000 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 2000 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2001` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row2001 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 2001 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2002` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row2002 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 2002 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2003` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row2003 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 2003 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2004` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row2004 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 2004 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2005` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row2005 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 2005 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2006` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row2006 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 2006 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2007` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row2007 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 2007 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2008` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row2008 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 2008 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `2000 ≤ j < 2009` pass. -/
theorem gradRows_block2000 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 2000 9 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      2000 2 := rangeAll_append gradRows_row2000 gradRows_row2001
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      2000 3 := rangeAll_append h1 gradRows_row2002
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      2000 4 := rangeAll_append h2 gradRows_row2003
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      2000 5 := rangeAll_append h3 gradRows_row2004
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      2000 6 := rangeAll_append h4 gradRows_row2005
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      2000 7 := rangeAll_append h5 gradRows_row2006
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      2000 8 := rangeAll_append h6 gradRows_row2007
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      2000 9 := rangeAll_append h7 gradRows_row2008
  exact h8

end NavierStokes.Nonuniqueness.Exact.EigenResidual
