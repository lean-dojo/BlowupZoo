/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows55
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 976 to 991 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 880 to 895 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row976` to `supRows_row991` (one example): one row each.
* `supRows_block976` (one example): the rows `976` to `991` together.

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

/-- The node test of the row `j = 976` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row976 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 976 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 977` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row977 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 977 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 978` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row978 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 978 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 979` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row979 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 979 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 980` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row980 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 980 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 981` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row981 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 981 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 982` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row982 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 982 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 983` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row983 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 983 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 984` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row984 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 984 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 985` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row985 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 985 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 986` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row986 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 986 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 987` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row987 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 987 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 988` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row988 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 988 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 989` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row989 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 989 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 990` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row990 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 990 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 991` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row991 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 991 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `976 ≤ j < 992` pass. -/
theorem supRows_block976 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 976 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 2 := rangeAll_append supRows_row976 supRows_row977
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 3 := rangeAll_append h1 supRows_row978
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 4 := rangeAll_append h2 supRows_row979
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 5 := rangeAll_append h3 supRows_row980
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 6 := rangeAll_append h4 supRows_row981
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 7 := rangeAll_append h5 supRows_row982
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 8 := rangeAll_append h6 supRows_row983
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 9 := rangeAll_append h7 supRows_row984
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 10 := rangeAll_append h8 supRows_row985
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 11 := rangeAll_append h9 supRows_row986
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 12 := rangeAll_append h10 supRows_row987
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 13 := rangeAll_append h11 supRows_row988
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 14 := rangeAll_append h12 supRows_row989
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 15 := rangeAll_append h13 supRows_row990
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      976 16 := rangeAll_append h14 supRows_row991
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
