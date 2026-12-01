/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows68
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1184 to 1199 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1088 to 1103 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1184` to `supRows_row1199` (one example): one row each.
* `supRows_block1184` (one example): the rows `1184` to `1199` together.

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

/-- The node test of the row `j = 1184` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1184 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1184 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1185` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1185 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1185 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1186` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1186 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1186 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1187` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1187 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1187 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1188` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1188 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1188 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1189` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1189 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1189 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1190` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1190 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1190 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1191` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1191 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1191 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1192` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1192 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1192 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1193` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1193 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1193 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1194` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1194 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1194 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1195` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1195 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1195 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1196` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1196 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1196 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1197` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1197 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1197 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1198` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1198 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1198 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1199` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1199 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1199 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1184 ≤ j < 1200` pass. -/
theorem supRows_block1184 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1184 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 2 := rangeAll_append supRows_row1184 supRows_row1185
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 3 := rangeAll_append h1 supRows_row1186
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 4 := rangeAll_append h2 supRows_row1187
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 5 := rangeAll_append h3 supRows_row1188
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 6 := rangeAll_append h4 supRows_row1189
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 7 := rangeAll_append h5 supRows_row1190
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 8 := rangeAll_append h6 supRows_row1191
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 9 := rangeAll_append h7 supRows_row1192
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 10 := rangeAll_append h8 supRows_row1193
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 11 := rangeAll_append h9 supRows_row1194
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 12 := rangeAll_append h10 supRows_row1195
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 13 := rangeAll_append h11 supRows_row1196
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 14 := rangeAll_append h12 supRows_row1197
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 15 := rangeAll_append h13 supRows_row1198
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1184 16 := rangeAll_append h14 supRows_row1199
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
