/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows46
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 832 to 847 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 736 to 751 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row832` to `supRows_row847` (one example): one row each.
* `supRows_block832` (one example): the rows `832` to `847` together.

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

/-- The node test of the row `j = 832` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row832 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 832 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 833` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row833 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 833 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 834` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row834 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 834 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 835` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row835 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 835 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 836` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row836 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 836 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 837` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row837 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 837 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 838` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row838 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 838 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 839` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row839 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 839 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 840` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row840 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 840 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 841` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row841 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 841 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 842` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row842 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 842 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 843` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row843 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 843 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 844` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row844 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 844 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 845` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row845 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 845 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 846` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row846 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 846 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 847` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row847 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 847 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `832 ≤ j < 848` pass. -/
theorem supRows_block832 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 832 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 2 := rangeAll_append supRows_row832 supRows_row833
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 3 := rangeAll_append h1 supRows_row834
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 4 := rangeAll_append h2 supRows_row835
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 5 := rangeAll_append h3 supRows_row836
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 6 := rangeAll_append h4 supRows_row837
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 7 := rangeAll_append h5 supRows_row838
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 8 := rangeAll_append h6 supRows_row839
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 9 := rangeAll_append h7 supRows_row840
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 10 := rangeAll_append h8 supRows_row841
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 11 := rangeAll_append h9 supRows_row842
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 12 := rangeAll_append h10 supRows_row843
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 13 := rangeAll_append h11 supRows_row844
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 14 := rangeAll_append h12 supRows_row845
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 15 := rangeAll_append h13 supRows_row846
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      832 16 := rangeAll_append h14 supRows_row847
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
