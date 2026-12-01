/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows45
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 816 to 831 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 720 to 735 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row816` to `supRows_row831` (one example): one row each.
* `supRows_block816` (one example): the rows `816` to `831` together.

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

/-- The node test of the row `j = 816` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row816 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 816 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 817` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row817 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 817 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 818` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row818 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 818 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 819` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row819 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 819 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 820` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row820 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 820 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 821` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row821 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 821 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 822` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row822 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 822 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 823` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row823 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 823 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 824` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row824 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 824 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 825` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row825 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 825 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 826` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row826 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 826 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 827` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row827 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 827 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 828` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row828 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 828 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 829` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row829 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 829 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 830` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row830 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 830 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 831` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row831 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 831 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `816 ≤ j < 832` pass. -/
theorem supRows_block816 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 816 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 2 := rangeAll_append supRows_row816 supRows_row817
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 3 := rangeAll_append h1 supRows_row818
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 4 := rangeAll_append h2 supRows_row819
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 5 := rangeAll_append h3 supRows_row820
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 6 := rangeAll_append h4 supRows_row821
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 7 := rangeAll_append h5 supRows_row822
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 8 := rangeAll_append h6 supRows_row823
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 9 := rangeAll_append h7 supRows_row824
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 10 := rangeAll_append h8 supRows_row825
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 11 := rangeAll_append h9 supRows_row826
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 12 := rangeAll_append h10 supRows_row827
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 13 := rangeAll_append h11 supRows_row828
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 14 := rangeAll_append h12 supRows_row829
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 15 := rangeAll_append h13 supRows_row830
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      816 16 := rangeAll_append h14 supRows_row831
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
