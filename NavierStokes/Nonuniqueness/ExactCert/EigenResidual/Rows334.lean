/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Rows329
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds -- shake: keep

/-!
# Rows 1670 to 1674 of the residual rule of the November eigenpair

## Motivation

Do the row checks of the residual of the eigenpair pass at these rows?

## The idea

Yes. For each row `β_j` of the range the kernel runs the row program and compares the six weighted
sums with the stored numbers. There is one declaration for each row, checked one after the other, so
that the kernel releases the numbers of a row before the next. This module imports the module of the
rows 1645 to 1649 only to be built after it: the 5 chains of modules keep the number of row checks
that run at the same time at 5.

## Main results

* `eigenRows_row1670` to `eigenRows_row1674` (one example): one row each.
* `eigenRows_block1670` (one example): the rows `1670` to `1674` together.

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

/-- The row check of the row `j = 1670` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row1670 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 1670 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 1671` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row1671 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 1671 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 1672` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row1672 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 1672 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 1673` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row1673 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 1673 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 1674` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row1674 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 1674 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the rows `1670 ≤ j < 1675` pass. -/
theorem eigenRows_block1670 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 1670 5 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      1670 2 := rangeAll_append eigenRows_row1670 eigenRows_row1671
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      1670 3 := rangeAll_append h1 eigenRows_row1672
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      1670 4 := rangeAll_append h2 eigenRows_row1673
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      1670 5 := rangeAll_append h3 eigenRows_row1674
  exact h4

end NavierStokes.Nonuniqueness.Exact.EigenResidual
