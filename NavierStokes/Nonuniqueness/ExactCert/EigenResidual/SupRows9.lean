/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows3
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 144 to 159 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 48 to 63 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row144` to `supRows_row159` (one example): one row each.
* `supRows_block144` (one example): the rows `144` to `159` together.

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

/-- The node test of the row `j = 144` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row144 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 144 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 145` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row145 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 145 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 146` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row146 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 146 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 147` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row147 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 147 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 148` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row148 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 148 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 149` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row149 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 149 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 150` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row150 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 150 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 151` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row151 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 151 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 152` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row152 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 152 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 153` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row153 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 153 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 154` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row154 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 154 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 155` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row155 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 155 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 156` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row156 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 156 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 157` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row157 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 157 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 158` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row158 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 158 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 159` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row159 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 159 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `144 ≤ j < 160` pass. -/
theorem supRows_block144 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 144 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 2 := rangeAll_append supRows_row144 supRows_row145
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 3 := rangeAll_append h1 supRows_row146
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 4 := rangeAll_append h2 supRows_row147
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 5 := rangeAll_append h3 supRows_row148
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 6 := rangeAll_append h4 supRows_row149
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 7 := rangeAll_append h5 supRows_row150
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 8 := rangeAll_append h6 supRows_row151
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 9 := rangeAll_append h7 supRows_row152
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 10 := rangeAll_append h8 supRows_row153
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 11 := rangeAll_append h9 supRows_row154
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 12 := rangeAll_append h10 supRows_row155
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 13 := rangeAll_append h11 supRows_row156
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 14 := rangeAll_append h12 supRows_row157
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 15 := rangeAll_append h13 supRows_row158
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      144 16 := rangeAll_append h14 supRows_row159
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
