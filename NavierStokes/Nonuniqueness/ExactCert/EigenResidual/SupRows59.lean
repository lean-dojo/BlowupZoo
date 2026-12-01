/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows53
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 944 to 959 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 848 to 863 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row944` to `supRows_row959` (one example): one row each.
* `supRows_block944` (one example): the rows `944` to `959` together.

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

/-- The node test of the row `j = 944` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row944 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 944 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 945` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row945 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 945 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 946` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row946 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 946 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 947` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row947 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 947 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 948` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row948 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 948 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 949` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row949 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 949 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 950` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row950 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 950 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 951` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row951 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 951 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 952` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row952 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 952 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 953` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row953 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 953 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 954` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row954 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 954 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 955` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row955 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 955 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 956` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row956 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 956 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 957` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row957 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 957 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 958` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row958 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 958 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 959` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row959 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 959 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `944 ≤ j < 960` pass. -/
theorem supRows_block944 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 944 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 2 := rangeAll_append supRows_row944 supRows_row945
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 3 := rangeAll_append h1 supRows_row946
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 4 := rangeAll_append h2 supRows_row947
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 5 := rangeAll_append h3 supRows_row948
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 6 := rangeAll_append h4 supRows_row949
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 7 := rangeAll_append h5 supRows_row950
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 8 := rangeAll_append h6 supRows_row951
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 9 := rangeAll_append h7 supRows_row952
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 10 := rangeAll_append h8 supRows_row953
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 11 := rangeAll_append h9 supRows_row954
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 12 := rangeAll_append h10 supRows_row955
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 13 := rangeAll_append h11 supRows_row956
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 14 := rangeAll_append h12 supRows_row957
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 15 := rangeAll_append h13 supRows_row958
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      944 16 := rangeAll_append h14 supRows_row959
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
