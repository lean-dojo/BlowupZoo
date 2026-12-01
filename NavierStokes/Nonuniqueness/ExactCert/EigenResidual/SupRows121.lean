/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows115
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1936 to 1951 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1840 to 1855 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1936` to `supRows_row1951` (one example): one row each.
* `supRows_block1936` (one example): the rows `1936` to `1951` together.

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

/-- The node test of the row `j = 1936` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1936 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1936 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1937` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1937 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1937 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1938` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1938 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1938 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1939` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1939 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1939 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1940` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1940 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1940 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1941` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1941 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1941 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1942` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1942 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1942 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1943` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1943 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1943 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1944` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1944 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1944 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1945` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1945 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1945 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1946` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1946 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1946 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1947` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1947 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1947 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1948` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1948 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1948 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1949` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1949 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1949 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1950` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1950 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1950 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1951` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1951 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1951 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1936 ≤ j < 1952` pass. -/
theorem supRows_block1936 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1936 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 2 := rangeAll_append supRows_row1936 supRows_row1937
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 3 := rangeAll_append h1 supRows_row1938
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 4 := rangeAll_append h2 supRows_row1939
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 5 := rangeAll_append h3 supRows_row1940
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 6 := rangeAll_append h4 supRows_row1941
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 7 := rangeAll_append h5 supRows_row1942
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 8 := rangeAll_append h6 supRows_row1943
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 9 := rangeAll_append h7 supRows_row1944
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 10 := rangeAll_append h8 supRows_row1945
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 11 := rangeAll_append h9 supRows_row1946
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 12 := rangeAll_append h10 supRows_row1947
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 13 := rangeAll_append h11 supRows_row1948
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 14 := rangeAll_append h12 supRows_row1949
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 15 := rangeAll_append h13 supRows_row1950
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1936 16 := rangeAll_append h14 supRows_row1951
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
