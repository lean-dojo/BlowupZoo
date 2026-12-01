/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds -- shake: keep

/-!
# Rows 5 to 9 of the residual rule of the November eigenpair

## Motivation

Do the row checks of the residual of the eigenpair pass at these rows?

## The idea

Yes. For each row `β_j` of the range the kernel runs the row program and compares the six weighted
sums with the stored numbers. There is one declaration for each row, checked one after the other, so
that the kernel releases the numbers of a row before the next. The modules of the rows form 5 chains
by their imports, and this one starts a chain.

## Main results

* `eigenRows_row5` to `eigenRows_row9` (one example): one row each.
* `eigenRows_block5` (one example): the rows `5` to `9` together.

## Relations

The check is `eigenRowCheckAt` of `EigenResidual.RowBounds`. The (4.65) certificate has the same
form of modules (`ExactCert/Residual/Rows*`). `EigenResidual.Rows` joins the blocks.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The row check of the row `j = 5` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row5 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 5 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 6` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row6 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 6 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 7` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row7 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 7 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 8` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row8 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 8 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 9` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row9 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 9 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the rows `5 ≤ j < 10` pass. -/
theorem eigenRows_block5 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 5 5 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      5 2 := rangeAll_append eigenRows_row5 eigenRows_row6
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      5 3 := rangeAll_append h1 eigenRows_row7
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      5 4 := rangeAll_append h2 eigenRows_row8
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      5 5 := rangeAll_append h3 eigenRows_row9
  exact h4

end NavierStokes.Nonuniqueness.Exact.EigenResidual
