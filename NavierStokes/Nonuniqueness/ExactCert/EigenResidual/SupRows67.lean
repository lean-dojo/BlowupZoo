/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows61
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1072 to 1087 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 976 to 991 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row1072` to `supRows_row1087` (one example): one row each.
* `supRows_block1072` (one example): the rows `1072` to `1087` together.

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

/-- The node test of the row `j = 1072` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1072 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1072 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1073` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1073 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1073 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1074` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1074 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1074 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1075` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1075 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1075 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1076` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1076 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1076 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1077` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1077 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1077 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1078` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1078 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1078 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1079` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1079 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1079 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1080` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1080 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1080 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1081` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1081 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1081 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1082` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1082 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1082 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1083` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1083 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1083 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1084` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1084 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1084 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1085` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1085 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1085 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1086` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1086 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1086 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1087` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1087 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1087 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1072 ≤ j < 1088` pass. -/
theorem supRows_block1072 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1072 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 2 := rangeAll_append supRows_row1072 supRows_row1073
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 3 := rangeAll_append h1 supRows_row1074
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 4 := rangeAll_append h2 supRows_row1075
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 5 := rangeAll_append h3 supRows_row1076
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 6 := rangeAll_append h4 supRows_row1077
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 7 := rangeAll_append h5 supRows_row1078
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 8 := rangeAll_append h6 supRows_row1079
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 9 := rangeAll_append h7 supRows_row1080
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 10 := rangeAll_append h8 supRows_row1081
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 11 := rangeAll_append h9 supRows_row1082
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 12 := rangeAll_append h10 supRows_row1083
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 13 := rangeAll_append h11 supRows_row1084
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 14 := rangeAll_append h12 supRows_row1085
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 15 := rangeAll_append h13 supRows_row1086
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1072 16 := rangeAll_append h14 supRows_row1087
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
