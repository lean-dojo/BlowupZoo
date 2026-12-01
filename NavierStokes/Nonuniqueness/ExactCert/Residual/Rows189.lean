/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Rows183
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds -- shake: keep

/-!
# Rows 945 to 949 of the residual rule of the November profile

## Motivation

Do the row checks of the residual of the November profile pass at these nodes?

## The idea

Yes. For each node `β_j` of the range the kernel runs the row program: it forms the 26 factor rows
at the 1411 nodes in `θ`, evaluates the three components of the node formula on pairs, and compares
the weighted sum of their squares with the stored bound. There is one declaration for each row,
checked one after the other, so that the kernel releases the numbers of a row before the next. This
module imports the module of the rows 915 to 919 only to be built after it: a row check holds about
6 GB in the kernel, and the 6 chains of modules keep the number of row checks that run at the same
time at 6.

## Main results

* `profileRows_row945` to `profileRows_row949` (one example): one row each.
* `profileRows_block945`: the rows `945` to `949` together.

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

/-- The row check of the node `j = 945` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row945 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 945 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 946` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row946 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 946 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 947` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row947 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 947 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 948` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row948 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 948 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 949` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row949 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 949 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the nodes `945 ≤ j < 950` pass. -/
theorem profileRows_block945 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 945 5 := by
  have h1 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      945 2 := rangeAll_append profileRows_row945 profileRows_row946
  have h2 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      945 3 := rangeAll_append h1 profileRows_row947
  have h3 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      945 4 := rangeAll_append h2 profileRows_row948
  have h4 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      945 5 := rangeAll_append h3 profileRows_row949
  exact h4

end NavierStokes.Nonuniqueness.Exact.Residual
