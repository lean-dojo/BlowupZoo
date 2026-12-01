/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows40
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 736 to 751 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 640 to 655 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row736` to `supRows_row751` (one example): one row each.
* `supRows_block736` (one example): the rows `736` to `751` together.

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

/-- The node test of the row `j = 736` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row736 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 736 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 737` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row737 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 737 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 738` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row738 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 738 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 739` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row739 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 739 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 740` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row740 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 740 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 741` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row741 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 741 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 742` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row742 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 742 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 743` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row743 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 743 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 744` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row744 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 744 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 745` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row745 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 745 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 746` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row746 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 746 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 747` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row747 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 747 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 748` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row748 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 748 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 749` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row749 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 749 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 750` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row750 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 750 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 751` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row751 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 751 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `736 ≤ j < 752` pass. -/
theorem supRows_block736 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 736 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 2 := rangeAll_append supRows_row736 supRows_row737
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 3 := rangeAll_append h1 supRows_row738
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 4 := rangeAll_append h2 supRows_row739
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 5 := rangeAll_append h3 supRows_row740
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 6 := rangeAll_append h4 supRows_row741
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 7 := rangeAll_append h5 supRows_row742
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 8 := rangeAll_append h6 supRows_row743
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 9 := rangeAll_append h7 supRows_row744
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 10 := rangeAll_append h8 supRows_row745
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 11 := rangeAll_append h9 supRows_row746
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 12 := rangeAll_append h10 supRows_row747
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 13 := rangeAll_append h11 supRows_row748
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 14 := rangeAll_append h12 supRows_row749
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 15 := rangeAll_append h13 supRows_row750
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      736 16 := rangeAll_append h14 supRows_row751
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
