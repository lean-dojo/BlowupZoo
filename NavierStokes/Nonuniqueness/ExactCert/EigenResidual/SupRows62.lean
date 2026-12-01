/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows56
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 992 to 1007 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 896 to 911 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row992` to `supRows_row1007` (one example): one row each.
* `supRows_block992` (one example): the rows `992` to `1007` together.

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

/-- The node test of the row `j = 992` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row992 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 992 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 993` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row993 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 993 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 994` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row994 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 994 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 995` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row995 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 995 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 996` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row996 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 996 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 997` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row997 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 997 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 998` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row998 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 998 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 999` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row999 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 999 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1000` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1000 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1000 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1001` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1001 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1001 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1002` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1002 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1002 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1003` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1003 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1003 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1004` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1004 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1004 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1005` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1005 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1005 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1006` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1006 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1006 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1007` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1007 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1007 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `992 ≤ j < 1008` pass. -/
theorem supRows_block992 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 992 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 2 := rangeAll_append supRows_row992 supRows_row993
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 3 := rangeAll_append h1 supRows_row994
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 4 := rangeAll_append h2 supRows_row995
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 5 := rangeAll_append h3 supRows_row996
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 6 := rangeAll_append h4 supRows_row997
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 7 := rangeAll_append h5 supRows_row998
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 8 := rangeAll_append h6 supRows_row999
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 9 := rangeAll_append h7 supRows_row1000
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 10 := rangeAll_append h8 supRows_row1001
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 11 := rangeAll_append h9 supRows_row1002
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 12 := rangeAll_append h10 supRows_row1003
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 13 := rangeAll_append h11 supRows_row1004
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 14 := rangeAll_append h12 supRows_row1005
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 15 := rangeAll_append h13 supRows_row1006
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      992 16 := rangeAll_append h14 supRows_row1007
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
