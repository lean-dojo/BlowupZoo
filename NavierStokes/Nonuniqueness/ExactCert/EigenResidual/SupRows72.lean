/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows66
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1152 to 1167 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1056 to 1071 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1152` to `supRows_row1167` (one example): one row each.
* `supRows_block1152` (one example): the rows `1152` to `1167` together.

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

/-- The node test of the row `j = 1152` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1152 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1152 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1153` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1153 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1153 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1154` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1154 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1154 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1155` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1155 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1155 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1156` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1156 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1156 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1157` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1157 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1157 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1158` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1158 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1158 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1159` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1159 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1159 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1160` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1160 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1160 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1161` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1161 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1161 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1162` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1162 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1162 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1163` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1163 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1163 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1164` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1164 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1164 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1165` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1165 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1165 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1166` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1166 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1166 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1167` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1167 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1167 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1152 ≤ j < 1168` pass. -/
theorem supRows_block1152 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1152 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 2 := rangeAll_append supRows_row1152 supRows_row1153
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 3 := rangeAll_append h1 supRows_row1154
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 4 := rangeAll_append h2 supRows_row1155
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 5 := rangeAll_append h3 supRows_row1156
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 6 := rangeAll_append h4 supRows_row1157
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 7 := rangeAll_append h5 supRows_row1158
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 8 := rangeAll_append h6 supRows_row1159
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 9 := rangeAll_append h7 supRows_row1160
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 10 := rangeAll_append h8 supRows_row1161
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 11 := rangeAll_append h9 supRows_row1162
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 12 := rangeAll_append h10 supRows_row1163
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 13 := rangeAll_append h11 supRows_row1164
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 14 := rangeAll_append h12 supRows_row1165
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 15 := rangeAll_append h13 supRows_row1166
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1152 16 := rangeAll_append h14 supRows_row1167
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
