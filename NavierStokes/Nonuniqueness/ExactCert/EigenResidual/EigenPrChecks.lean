/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPrRows
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPrRows -- shake: keep

/-!
# The stored pressure rows of the November eigenpair are checked

## Motivation

Are the stored pressure rows the coefficients of the authors' file, up to the rounding to the grid
`2^-120`?

## The idea

Yes. The kernel decodes each binary64 word, rounds it toward zero on the grid and compares with the
stored slot, and it checks that every slot is at most `2^125`. This is done for all 45000 words. The
3 checked ranges cover all 300 indices, and `CAS.Numerics.rangeAll_append` joins them.

## Main results

* `eigenPr_range0` (one example): the indices `0` to `99`.
* `eigenPr_range100` (one example): the indices `100` to `199`.
* `eigenPr_range200` (one example): the indices `200` to `299`.
* `eigenPr_check` (one example): all 300 indices.

## Relations

The test is `dataCheck` of `Residual.DataRows`. `EigenResidual.EigenArrays` draws the consequences:
packed data, and the distance `2^-120` of the stored words from the rows. The (4.65) certificate
checks the rows of the profile the same way (`ExactCert/Residual/RadChecks.lean`).

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- For the indices `0 ≤ m < 100`, the stored pressure row holds the numerators of its 150 words on
the grid `2^-120`, rounded toward zero, and every slot is at most `2^125`. -/
theorem eigenPr_range0 :
    RangeAll (fun m : Fin 300 ↦
      dataCheck 150 (eigenPr m) (Data.word Data.Eigenpair.p m) = true) 0 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `100 ≤ m < 200`, the stored pressure row holds the numerators of its 150 words
on the grid `2^-120`, rounded toward zero, and every slot is at most `2^125`. -/
theorem eigenPr_range100 :
    RangeAll (fun m : Fin 300 ↦
      dataCheck 150 (eigenPr m) (Data.word Data.Eigenpair.p m) = true) 100 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `200 ≤ m < 300`, the stored pressure row holds the numerators of its 150 words
on the grid `2^-120`, rounded toward zero, and every slot is at most `2^125`. -/
theorem eigenPr_range200 :
    RangeAll (fun m : Fin 300 ↦
      dataCheck 150 (eigenPr m) (Data.word Data.Eigenpair.p m) = true) 200 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For all 300 indices, the stored pressure row holds the numerators of its 150 words on the grid
`2^-120`, rounded toward zero, and every slot is at most `2^125`. -/
theorem eigenPr_check : ∀ m : Fin 300,
    dataCheck 150 (eigenPr m) (Data.word Data.Eigenpair.p m) = true := by
  have h0 : RangeAll (fun m : Fin 300 ↦
      dataCheck 150 (eigenPr m) (Data.word Data.Eigenpair.p m) = true)
      100 200 := rangeAll_append eigenPr_range100 eigenPr_range200
  have h1 : RangeAll (fun m : Fin 300 ↦
      dataCheck 150 (eigenPr m) (Data.word Data.Eigenpair.p m) = true)
      0 300 := rangeAll_append eigenPr_range0 h0
  exact forall_of_rangeAll h1

end NavierStokes.Nonuniqueness.Exact.EigenResidual
