/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows2
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 128 to 143 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 32 to 47 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row128` to `supRows_row143` (one example): one row each.
* `supRows_block128` (one example): the rows `128` to `143` together.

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

/-- The node test of the row `j = 128` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row128 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 128 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 129` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row129 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 129 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 130` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row130 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 130 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 131` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row131 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 131 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 132` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row132 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 132 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 133` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row133 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 133 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 134` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row134 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 134 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 135` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row135 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 135 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 136` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row136 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 136 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 137` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row137 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 137 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 138` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row138 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 138 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 139` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row139 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 139 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 140` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row140 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 140 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 141` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row141 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 141 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 142` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row142 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 142 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 143` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row143 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 143 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `128 ≤ j < 144` pass. -/
theorem supRows_block128 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 128 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 2 := rangeAll_append supRows_row128 supRows_row129
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 3 := rangeAll_append h1 supRows_row130
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 4 := rangeAll_append h2 supRows_row131
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 5 := rangeAll_append h3 supRows_row132
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 6 := rangeAll_append h4 supRows_row133
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 7 := rangeAll_append h5 supRows_row134
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 8 := rangeAll_append h6 supRows_row135
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 9 := rangeAll_append h7 supRows_row136
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 10 := rangeAll_append h8 supRows_row137
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 11 := rangeAll_append h9 supRows_row138
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 12 := rangeAll_append h10 supRows_row139
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 13 := rangeAll_append h11 supRows_row140
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 14 := rangeAll_append h12 supRows_row141
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 15 := rangeAll_append h13 supRows_row142
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      128 16 := rangeAll_append h14 supRows_row143
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
