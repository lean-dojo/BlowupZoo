/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenRadRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenDataChecks
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenRadRows -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenDataChecks -- shake: keep

/-!
# The stored radial rows of the columns `l ≥ 1` of the November eigenfunction are checked

## Motivation

Are the stored radial rows of the columns `l ≥ 1` the coefficients of the authors' file, up to the
rounding to the grid `2^-120`?

## The idea

Yes. The kernel decodes each binary64 word, rounds it toward zero on the grid and compares with the
stored slot, and it checks that every slot is at most `2^125`. This is done for the 44700 words of
the columns `l ≥ 1`; slot `0` of a row must hold the bias, so that it stands for zero. The 3 checked
ranges cover all 300 indices, and `CAS.Numerics.rangeAll_append` joins them.

## Main results

* `eigenRad_range0` (one example): the indices `0` to `99`.
* `eigenRad_range100` (one example): the indices `100` to `199`.
* `eigenRad_range200` (one example): the indices `200` to `299`.
* `eigenRad_check` (one example): all 300 indices.

## Relations

The test is `laterDataCheck` of `EigenResidual.EigenDataChecks`. `EigenResidual.EigenArrays` draws
the consequences: packed data, and the distance `2^-120` of the stored words from the rows. The
(4.65) certificate checks the rows of the profile the same way
(`ExactCert/Residual/RadChecks.lean`).

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- For the indices `0 ≤ m < 100`, the stored radial row of the columns `l ≥ 1` holds the bias in
slot `0` and the numerators of its words `l ≥ 1` on the grid `2^-120`, rounded toward zero, and
every slot is at most `2^125`. -/
theorem eigenRad_range0 :
    RangeAll (fun m : Fin 300 ↦
      laterDataCheck 150 (eigenRad m) (Data.word Data.Eigenpair.u1 m) = true) 0 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `100 ≤ m < 200`, the stored radial row of the columns `l ≥ 1` holds the bias in
slot `0` and the numerators of its words `l ≥ 1` on the grid `2^-120`, rounded toward zero, and
every slot is at most `2^125`. -/
theorem eigenRad_range100 :
    RangeAll (fun m : Fin 300 ↦
      laterDataCheck 150 (eigenRad m) (Data.word Data.Eigenpair.u1 m) = true) 100 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `200 ≤ m < 300`, the stored radial row of the columns `l ≥ 1` holds the bias in
slot `0` and the numerators of its words `l ≥ 1` on the grid `2^-120`, rounded toward zero, and
every slot is at most `2^125`. -/
theorem eigenRad_range200 :
    RangeAll (fun m : Fin 300 ↦
      laterDataCheck 150 (eigenRad m) (Data.word Data.Eigenpair.u1 m) = true) 200 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For all 300 indices, the stored radial row of the columns `l ≥ 1` holds the bias in slot `0` and
the numerators of its words `l ≥ 1` on the grid `2^-120`, rounded toward zero, and every slot is at
most `2^125`. -/
theorem eigenRad_check : ∀ m : Fin 300,
    laterDataCheck 150 (eigenRad m) (Data.word Data.Eigenpair.u1 m) = true := by
  have h0 : RangeAll (fun m : Fin 300 ↦
      laterDataCheck 150 (eigenRad m) (Data.word Data.Eigenpair.u1 m) = true)
      100 200 := rangeAll_append eigenRad_range100 eigenRad_range200
  have h1 : RangeAll (fun m : Fin 300 ↦
      laterDataCheck 150 (eigenRad m) (Data.word Data.Eigenpair.u1 m) = true)
      0 300 := rangeAll_append eigenRad_range0 h0
  exact forall_of_rangeAll h1

end NavierStokes.Nonuniqueness.Exact.EigenResidual
