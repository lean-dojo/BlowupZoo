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
# Rows 20 to 24 of the residual rule of the November eigenpair

## Motivation

Do the row checks of the residual of the eigenpair pass at these rows?

## The idea

Yes. For each row `β_j` of the range the kernel runs the row program and compares the six weighted
sums with the stored numbers. There is one declaration for each row, checked one after the other, so
that the kernel releases the numbers of a row before the next. The modules of the rows form 5 chains
by their imports, and this one starts a chain.

## Main results

* `eigenRows_row20` to `eigenRows_row24` (one example): one row each.
* `eigenRows_block20` (one example): the rows `20` to `24` together.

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

/-- The row check of the row `j = 20` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row20 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 20 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 21` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row21 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 21 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 22` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row22 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 22 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 23` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row23 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 23 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 24` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row24 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 24 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the rows `20 ≤ j < 25` pass. -/
theorem eigenRows_block20 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 20 5 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      20 2 := rangeAll_append eigenRows_row20 eigenRows_row21
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      20 3 := rangeAll_append h1 eigenRows_row22
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      20 4 := rangeAll_append h2 eigenRows_row23
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      20 5 := rangeAll_append h3 eigenRows_row24
  exact h4

end NavierStokes.Nonuniqueness.Exact.EigenResidual
