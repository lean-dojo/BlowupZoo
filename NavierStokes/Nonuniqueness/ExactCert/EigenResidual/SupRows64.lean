/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows58
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1024 to 1039 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 928 to 943 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row1024` to `supRows_row1039` (one example): one row each.
* `supRows_block1024` (one example): the rows `1024` to `1039` together.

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

/-- The node test of the row `j = 1024` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1024 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1024 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1025` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1025 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1025 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1026` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1026 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1026 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1027` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1027 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1027 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1028` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1028 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1028 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1029` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1029 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1029 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1030` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1030 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1030 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1031` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1031 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1031 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1032` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1032 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1032 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1033` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1033 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1033 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1034` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1034 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1034 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1035` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1035 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1035 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1036` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1036 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1036 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1037` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1037 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1037 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1038` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1038 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1038 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1039` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1039 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1039 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1024 ≤ j < 1040` pass. -/
theorem supRows_block1024 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1024 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 2 := rangeAll_append supRows_row1024 supRows_row1025
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 3 := rangeAll_append h1 supRows_row1026
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 4 := rangeAll_append h2 supRows_row1027
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 5 := rangeAll_append h3 supRows_row1028
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 6 := rangeAll_append h4 supRows_row1029
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 7 := rangeAll_append h5 supRows_row1030
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 8 := rangeAll_append h6 supRows_row1031
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 9 := rangeAll_append h7 supRows_row1032
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 10 := rangeAll_append h8 supRows_row1033
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 11 := rangeAll_append h9 supRows_row1034
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 12 := rangeAll_append h10 supRows_row1035
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 13 := rangeAll_append h11 supRows_row1036
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 14 := rangeAll_append h12 supRows_row1037
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 15 := rangeAll_append h13 supRows_row1038
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1024 16 := rangeAll_append h14 supRows_row1039
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
