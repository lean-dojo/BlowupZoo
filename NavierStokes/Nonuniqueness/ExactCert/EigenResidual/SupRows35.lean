/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows29
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 560 to 575 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 464 to 479 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row560` to `supRows_row575` (one example): one row each.
* `supRows_block560` (one example): the rows `560` to `575` together.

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

/-- The node test of the row `j = 560` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row560 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 560 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 561` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row561 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 561 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 562` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row562 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 562 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 563` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row563 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 563 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 564` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row564 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 564 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 565` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row565 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 565 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 566` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row566 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 566 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 567` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row567 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 567 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 568` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row568 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 568 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 569` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row569 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 569 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 570` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row570 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 570 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 571` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row571 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 571 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 572` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row572 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 572 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 573` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row573 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 573 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 574` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row574 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 574 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 575` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row575 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 575 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `560 ≤ j < 576` pass. -/
theorem supRows_block560 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 560 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 2 := rangeAll_append supRows_row560 supRows_row561
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 3 := rangeAll_append h1 supRows_row562
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 4 := rangeAll_append h2 supRows_row563
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 5 := rangeAll_append h3 supRows_row564
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 6 := rangeAll_append h4 supRows_row565
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 7 := rangeAll_append h5 supRows_row566
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 8 := rangeAll_append h6 supRows_row567
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 9 := rangeAll_append h7 supRows_row568
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 10 := rangeAll_append h8 supRows_row569
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 11 := rangeAll_append h9 supRows_row570
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 12 := rangeAll_append h10 supRows_row571
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 13 := rangeAll_append h11 supRows_row572
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 14 := rangeAll_append h12 supRows_row573
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 15 := rangeAll_append h13 supRows_row574
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      560 16 := rangeAll_append h14 supRows_row575
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
