/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows54
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 960 to 975 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 864 to 879 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row960` to `supRows_row975` (one example): one row each.
* `supRows_block960` (one example): the rows `960` to `975` together.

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

/-- The node test of the row `j = 960` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row960 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 960 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 961` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row961 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 961 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 962` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row962 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 962 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 963` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row963 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 963 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 964` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row964 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 964 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 965` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row965 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 965 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 966` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row966 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 966 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 967` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row967 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 967 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 968` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row968 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 968 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 969` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row969 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 969 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 970` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row970 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 970 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 971` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row971 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 971 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 972` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row972 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 972 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 973` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row973 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 973 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 974` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row974 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 974 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 975` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row975 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 975 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `960 ≤ j < 976` pass. -/
theorem supRows_block960 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 960 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 2 := rangeAll_append supRows_row960 supRows_row961
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 3 := rangeAll_append h1 supRows_row962
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 4 := rangeAll_append h2 supRows_row963
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 5 := rangeAll_append h3 supRows_row964
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 6 := rangeAll_append h4 supRows_row965
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 7 := rangeAll_append h5 supRows_row966
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 8 := rangeAll_append h6 supRows_row967
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 9 := rangeAll_append h7 supRows_row968
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 10 := rangeAll_append h8 supRows_row969
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 11 := rangeAll_append h9 supRows_row970
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 12 := rangeAll_append h10 supRows_row971
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 13 := rangeAll_append h11 supRows_row972
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 14 := rangeAll_append h12 supRows_row973
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 15 := rangeAll_append h13 supRows_row974
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      960 16 := rangeAll_append h14 supRows_row975
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
