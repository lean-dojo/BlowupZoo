/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows63
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1104 to 1119 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1008 to 1023 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1104` to `supRows_row1119` (one example): one row each.
* `supRows_block1104` (one example): the rows `1104` to `1119` together.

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

/-- The node test of the row `j = 1104` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1104 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1104 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1105` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1105 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1105 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1106` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1106 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1106 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1107` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1107 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1107 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1108` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1108 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1108 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1109` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1109 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1109 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1110` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1110 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1110 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1111` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1111 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1111 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1112` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1112 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1112 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1113` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1113 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1113 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1114` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1114 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1114 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1115` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1115 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1115 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1116` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1116 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1116 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1117` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1117 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1117 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1118` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1118 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1118 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1119` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1119 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1119 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1104 ≤ j < 1120` pass. -/
theorem supRows_block1104 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1104 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 2 := rangeAll_append supRows_row1104 supRows_row1105
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 3 := rangeAll_append h1 supRows_row1106
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 4 := rangeAll_append h2 supRows_row1107
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 5 := rangeAll_append h3 supRows_row1108
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 6 := rangeAll_append h4 supRows_row1109
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 7 := rangeAll_append h5 supRows_row1110
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 8 := rangeAll_append h6 supRows_row1111
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 9 := rangeAll_append h7 supRows_row1112
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 10 := rangeAll_append h8 supRows_row1113
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 11 := rangeAll_append h9 supRows_row1114
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 12 := rangeAll_append h10 supRows_row1115
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 13 := rangeAll_append h11 supRows_row1116
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 14 := rangeAll_append h12 supRows_row1117
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 15 := rangeAll_append h13 supRows_row1118
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1104 16 := rangeAll_append h14 supRows_row1119
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
