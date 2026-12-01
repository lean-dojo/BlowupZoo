/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 0 to 15 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. The modules of the rows form 6
chains by their imports, and this one starts a chain.

## Main results

* `supRows_row0` to `supRows_row15` (one example): one row each.
* `supRows_block0` (one example): the rows `0` to `15` together.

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

/-- The node test of the row `j = 0` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row0 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 0 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row2 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 2 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 3` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row3 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 3 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 4` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row4 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 4 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 5` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row5 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 5 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 6` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row6 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 6 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 7` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row7 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 7 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 8` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row8 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 8 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 9` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row9 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 9 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 10` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row10 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 10 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 11` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row11 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 11 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 12` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row12 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 12 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 13` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row13 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 13 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 14` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row14 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 14 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 15` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row15 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 15 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `0 ≤ j < 16` pass. -/
theorem supRows_block0 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 0 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 2 := rangeAll_append supRows_row0 supRows_row1
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 3 := rangeAll_append h1 supRows_row2
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 4 := rangeAll_append h2 supRows_row3
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 5 := rangeAll_append h3 supRows_row4
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 6 := rangeAll_append h4 supRows_row5
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 7 := rangeAll_append h5 supRows_row6
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 8 := rangeAll_append h6 supRows_row7
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 9 := rangeAll_append h7 supRows_row8
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 10 := rangeAll_append h8 supRows_row9
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 11 := rangeAll_append h9 supRows_row10
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 12 := rangeAll_append h10 supRows_row11
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 13 := rangeAll_append h11 supRows_row12
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 14 := rangeAll_append h12 supRows_row13
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 15 := rangeAll_append h13 supRows_row14
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      0 16 := rangeAll_append h14 supRows_row15
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
