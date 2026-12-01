/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows67
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1168 to 1183 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1072 to 1087 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1168` to `supRows_row1183` (one example): one row each.
* `supRows_block1168` (one example): the rows `1168` to `1183` together.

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

/-- The node test of the row `j = 1168` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1168 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1168 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1169` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1169 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1169 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1170` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1170 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1170 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1171` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1171 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1171 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1172` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1172 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1172 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1173` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1173 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1173 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1174` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1174 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1174 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1175` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1175 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1175 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1176` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1176 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1176 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1177` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1177 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1177 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1178` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1178 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1178 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1179` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1179 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1179 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1180` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1180 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1180 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1181` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1181 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1181 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1182` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1182 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1182 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1183` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1183 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1183 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1168 ≤ j < 1184` pass. -/
theorem supRows_block1168 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1168 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 2 := rangeAll_append supRows_row1168 supRows_row1169
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 3 := rangeAll_append h1 supRows_row1170
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 4 := rangeAll_append h2 supRows_row1171
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 5 := rangeAll_append h3 supRows_row1172
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 6 := rangeAll_append h4 supRows_row1173
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 7 := rangeAll_append h5 supRows_row1174
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 8 := rangeAll_append h6 supRows_row1175
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 9 := rangeAll_append h7 supRows_row1176
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 10 := rangeAll_append h8 supRows_row1177
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 11 := rangeAll_append h9 supRows_row1178
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 12 := rangeAll_append h10 supRows_row1179
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 13 := rangeAll_append h11 supRows_row1180
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 14 := rangeAll_append h12 supRows_row1181
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 15 := rangeAll_append h13 supRows_row1182
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1168 16 := rangeAll_append h14 supRows_row1183
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
