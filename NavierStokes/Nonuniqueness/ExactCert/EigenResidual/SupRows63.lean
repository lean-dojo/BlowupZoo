/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows57
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1008 to 1023 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 912 to 927 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row1008` to `supRows_row1023` (one example): one row each.
* `supRows_block1008` (one example): the rows `1008` to `1023` together.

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

/-- The node test of the row `j = 1008` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1008 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1008 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1009` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1009 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1009 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1010` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1010 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1010 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1011` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1011 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1011 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1012` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1012 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1012 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1013` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1013 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1013 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1014` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1014 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1014 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1015` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1015 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1015 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1016` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1016 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1016 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1017` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1017 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1017 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1018` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1018 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1018 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1019` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1019 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1019 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1020` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1020 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1020 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1021` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1021 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1021 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1022` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1022 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1022 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1023` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1023 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1023 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1008 ≤ j < 1024` pass. -/
theorem supRows_block1008 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1008 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 2 := rangeAll_append supRows_row1008 supRows_row1009
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 3 := rangeAll_append h1 supRows_row1010
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 4 := rangeAll_append h2 supRows_row1011
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 5 := rangeAll_append h3 supRows_row1012
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 6 := rangeAll_append h4 supRows_row1013
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 7 := rangeAll_append h5 supRows_row1014
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 8 := rangeAll_append h6 supRows_row1015
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 9 := rangeAll_append h7 supRows_row1016
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 10 := rangeAll_append h8 supRows_row1017
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 11 := rangeAll_append h9 supRows_row1018
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 12 := rangeAll_append h10 supRows_row1019
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 13 := rangeAll_append h11 supRows_row1020
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 14 := rangeAll_append h12 supRows_row1021
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 15 := rangeAll_append h13 supRows_row1022
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1008 16 := rangeAll_append h14 supRows_row1023
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
