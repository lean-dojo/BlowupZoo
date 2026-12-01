/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows117
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1968 to 1983 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1872 to 1887 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1968` to `supRows_row1983` (one example): one row each.
* `supRows_block1968` (one example): the rows `1968` to `1983` together.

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

/-- The node test of the row `j = 1968` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1968 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1968 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1969` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1969 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1969 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1970` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1970 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1970 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1971` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1971 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1971 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1972` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1972 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1972 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1973` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1973 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1973 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1974` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1974 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1974 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1975` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1975 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1975 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1976` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1976 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1976 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1977` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1977 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1977 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1978` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1978 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1978 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1979` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1979 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1979 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1980` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1980 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1980 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1981` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1981 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1981 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1982` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1982 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1982 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1983` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1983 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1983 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1968 ≤ j < 1984` pass. -/
theorem supRows_block1968 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1968 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 2 := rangeAll_append supRows_row1968 supRows_row1969
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 3 := rangeAll_append h1 supRows_row1970
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 4 := rangeAll_append h2 supRows_row1971
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 5 := rangeAll_append h3 supRows_row1972
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 6 := rangeAll_append h4 supRows_row1973
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 7 := rangeAll_append h5 supRows_row1974
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 8 := rangeAll_append h6 supRows_row1975
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 9 := rangeAll_append h7 supRows_row1976
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 10 := rangeAll_append h8 supRows_row1977
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 11 := rangeAll_append h9 supRows_row1978
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 12 := rangeAll_append h10 supRows_row1979
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 13 := rangeAll_append h11 supRows_row1980
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 14 := rangeAll_append h12 supRows_row1981
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 15 := rangeAll_append h13 supRows_row1982
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1968 16 := rangeAll_append h14 supRows_row1983
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
