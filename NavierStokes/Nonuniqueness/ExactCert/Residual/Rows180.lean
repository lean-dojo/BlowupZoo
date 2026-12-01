/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Rows174
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds -- shake: keep

/-!
# Rows 900 to 904 of the residual rule of the November profile

## Motivation

Do the row checks of the residual of the November profile pass at these nodes?

## The idea

Yes. For each node `β_j` of the range the kernel runs the row program: it forms the 26 factor rows
at the 1411 nodes in `θ`, evaluates the three components of the node formula on pairs, and compares
the weighted sum of their squares with the stored bound. There is one declaration for each row,
checked one after the other, so that the kernel releases the numbers of a row before the next. This
module imports the module of the rows 870 to 874 only to be built after it: a row check holds about
6 GB in the kernel, and the 6 chains of modules keep the number of row checks that run at the same
time at 6.

## Main results

* `profileRows_row900` to `profileRows_row904` (one example): one row each.
* `profileRows_block900`: the rows `900` to `904` together.

## Relations

The check is `profileRowCheck` of `Residual.RowBounds`. Level 8 has the same form of modules for its
refined candidate (`Profile/Certificates/RefinedResidualRows*`). `Residual.Rows` joins the blocks.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- The row check of the node `j = 900` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row900 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 900 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 901` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row901 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 901 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 902` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row902 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 902 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 903` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row903 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 903 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 904` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row904 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 904 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the nodes `900 ≤ j < 905` pass. -/
theorem profileRows_block900 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 900 5 := by
  have h1 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      900 2 := rangeAll_append profileRows_row900 profileRows_row901
  have h2 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      900 3 := rangeAll_append h1 profileRows_row902
  have h3 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      900 4 := rangeAll_append h2 profileRows_row903
  have h4 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      900 5 := rangeAll_append h3 profileRows_row904
  exact h4

end NavierStokes.Nonuniqueness.Exact.Residual
