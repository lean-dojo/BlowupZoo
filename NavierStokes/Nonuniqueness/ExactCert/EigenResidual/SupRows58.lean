/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows52
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 928 to 943 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 832 to 847 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row928` to `supRows_row943` (one example): one row each.
* `supRows_block928` (one example): the rows `928` to `943` together.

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

/-- The node test of the row `j = 928` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row928 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 928 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 929` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row929 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 929 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 930` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row930 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 930 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 931` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row931 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 931 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 932` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row932 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 932 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 933` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row933 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 933 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 934` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row934 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 934 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 935` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row935 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 935 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 936` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row936 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 936 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 937` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row937 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 937 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 938` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row938 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 938 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 939` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row939 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 939 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 940` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row940 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 940 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 941` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row941 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 941 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 942` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row942 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 942 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 943` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row943 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 943 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `928 ≤ j < 944` pass. -/
theorem supRows_block928 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 928 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 2 := rangeAll_append supRows_row928 supRows_row929
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 3 := rangeAll_append h1 supRows_row930
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 4 := rangeAll_append h2 supRows_row931
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 5 := rangeAll_append h3 supRows_row932
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 6 := rangeAll_append h4 supRows_row933
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 7 := rangeAll_append h5 supRows_row934
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 8 := rangeAll_append h6 supRows_row935
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 9 := rangeAll_append h7 supRows_row936
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 10 := rangeAll_append h8 supRows_row937
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 11 := rangeAll_append h9 supRows_row938
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 12 := rangeAll_append h10 supRows_row939
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 13 := rangeAll_append h11 supRows_row940
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 14 := rangeAll_append h12 supRows_row941
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 15 := rangeAll_append h13 supRows_row942
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      928 16 := rangeAll_append h14 supRows_row943
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
