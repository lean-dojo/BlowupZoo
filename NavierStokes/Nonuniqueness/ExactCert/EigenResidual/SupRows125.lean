/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows119
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 2000 to 2008 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1904 to 1919 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row2000` to `supRows_row2008` (one example): one row each.
* `supRows_block2000` (one example): the rows `2000` to `2008` together.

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

/-- The node test of the row `j = 2000` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row2000 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 2000 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2001` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row2001 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 2001 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2002` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row2002 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 2002 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2003` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row2003 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 2003 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2004` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row2004 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 2004 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2005` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row2005 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 2005 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2006` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row2006 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 2006 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2007` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row2007 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 2007 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 2008` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row2008 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 2008 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `2000 ≤ j < 2009` pass. -/
theorem supRows_block2000 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 2000 9 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      2000 2 := rangeAll_append supRows_row2000 supRows_row2001
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      2000 3 := rangeAll_append h1 supRows_row2002
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      2000 4 := rangeAll_append h2 supRows_row2003
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      2000 5 := rangeAll_append h3 supRows_row2004
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      2000 6 := rangeAll_append h4 supRows_row2005
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      2000 7 := rangeAll_append h5 supRows_row2006
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      2000 8 := rangeAll_append h6 supRows_row2007
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      2000 9 := rangeAll_append h7 supRows_row2008
  exact h8

end NavierStokes.Nonuniqueness.Exact.EigenResidual
