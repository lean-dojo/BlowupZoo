/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows47
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 848 to 863 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 752 to 767 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row848` to `supRows_row863` (one example): one row each.
* `supRows_block848` (one example): the rows `848` to `863` together.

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

/-- The node test of the row `j = 848` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row848 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 848 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 849` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row849 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 849 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 850` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row850 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 850 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 851` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row851 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 851 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 852` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row852 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 852 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 853` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row853 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 853 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 854` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row854 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 854 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 855` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row855 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 855 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 856` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row856 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 856 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 857` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row857 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 857 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 858` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row858 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 858 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 859` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row859 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 859 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 860` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row860 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 860 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 861` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row861 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 861 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 862` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row862 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 862 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 863` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row863 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 863 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `848 ≤ j < 864` pass. -/
theorem supRows_block848 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 848 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 2 := rangeAll_append supRows_row848 supRows_row849
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 3 := rangeAll_append h1 supRows_row850
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 4 := rangeAll_append h2 supRows_row851
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 5 := rangeAll_append h3 supRows_row852
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 6 := rangeAll_append h4 supRows_row853
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 7 := rangeAll_append h5 supRows_row854
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 8 := rangeAll_append h6 supRows_row855
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 9 := rangeAll_append h7 supRows_row856
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 10 := rangeAll_append h8 supRows_row857
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 11 := rangeAll_append h9 supRows_row858
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 12 := rangeAll_append h10 supRows_row859
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 13 := rangeAll_append h11 supRows_row860
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 14 := rangeAll_append h12 supRows_row861
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 15 := rangeAll_append h13 supRows_row862
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      848 16 := rangeAll_append h14 supRows_row863
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
