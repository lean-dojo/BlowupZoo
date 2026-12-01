/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows32
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 608 to 623 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 512 to 527 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row608` to `supRows_row623` (one example): one row each.
* `supRows_block608` (one example): the rows `608` to `623` together.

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

/-- The node test of the row `j = 608` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row608 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 608 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 609` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row609 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 609 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 610` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row610 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 610 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 611` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row611 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 611 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 612` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row612 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 612 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 613` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row613 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 613 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 614` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row614 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 614 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 615` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row615 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 615 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 616` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row616 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 616 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 617` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row617 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 617 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 618` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row618 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 618 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 619` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row619 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 619 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 620` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row620 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 620 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 621` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row621 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 621 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 622` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row622 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 622 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 623` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row623 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 623 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `608 ≤ j < 624` pass. -/
theorem supRows_block608 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 608 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 2 := rangeAll_append supRows_row608 supRows_row609
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 3 := rangeAll_append h1 supRows_row610
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 4 := rangeAll_append h2 supRows_row611
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 5 := rangeAll_append h3 supRows_row612
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 6 := rangeAll_append h4 supRows_row613
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 7 := rangeAll_append h5 supRows_row614
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 8 := rangeAll_append h6 supRows_row615
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 9 := rangeAll_append h7 supRows_row616
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 10 := rangeAll_append h8 supRows_row617
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 11 := rangeAll_append h9 supRows_row618
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 12 := rangeAll_append h10 supRows_row619
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 13 := rangeAll_append h11 supRows_row620
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 14 := rangeAll_append h12 supRows_row621
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 15 := rangeAll_append h13 supRows_row622
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      608 16 := rangeAll_append h14 supRows_row623
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
