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
# Rows 10 to 14 of the residual rule of the November eigenpair

## Motivation

Do the row checks of the residual of the eigenpair pass at these rows?

## The idea

Yes. For each row `β_j` of the range the kernel runs the row program and compares the six weighted
sums with the stored numbers. There is one declaration for each row, checked one after the other, so
that the kernel releases the numbers of a row before the next. The modules of the rows form 5 chains
by their imports, and this one starts a chain.

## Main results

* `eigenRows_row10` to `eigenRows_row14` (one example): one row each.
* `eigenRows_block10` (one example): the rows `10` to `14` together.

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

/-- The row check of the row `j = 10` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row10 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 10 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 11` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row11 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 11 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 12` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row12 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 12 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 13` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row13 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 13 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 14` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row14 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 14 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the rows `10 ≤ j < 15` pass. -/
theorem eigenRows_block10 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 10 5 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      10 2 := rangeAll_append eigenRows_row10 eigenRows_row11
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      10 3 := rangeAll_append h1 eigenRows_row12
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      10 4 := rangeAll_append h2 eigenRows_row13
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      10 5 := rangeAll_append h3 eigenRows_row14
  exact h4

end NavierStokes.Nonuniqueness.Exact.EigenResidual
