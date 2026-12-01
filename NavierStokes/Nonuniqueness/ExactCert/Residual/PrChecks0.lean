/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.PrRows
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.PrRows -- shake: keep

/-!
# The stored pressure rows of the November profile are checked: the indices 0 to 399

## Motivation

Are the stored pressure rows the coefficients of the authors' file, up to the rounding to the grid
`2^-120`?

## The idea

Yes. For each of the 245000 words the kernel decodes the binary64 word, rounds it toward zero on the
grid and compares with the stored slot, and it checks that the slot is at most `2^125`.

## Main results

* `profilePr_range0` (one example): the indices `0` to `99`.
* `profilePr_range100` (one example): the indices `100` to `199`.
* `profilePr_range200` (one example): the indices `200` to `299`.
* `profilePr_range300` (one example): the indices `300` to `399`.

## Relations

The check is `dataCheck` of `Residual.DataRows`; `Residual.ProfileRows` draws the consequences.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- For the indices `0 ≤ m < 100`, the stored pressure row holds the numerators of its 350 words on
the grid `2^-120`, rounded toward zero, and every slot is at most `2^125`. -/
theorem profilePr_range0 :
    RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profilePr m) (Data.word Data.Profile.p m) = true) 0 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `100 ≤ m < 200`, the stored pressure row holds the numerators of its 350 words
on the grid `2^-120`, rounded toward zero, and every slot is at most `2^125`. -/
theorem profilePr_range100 :
    RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profilePr m) (Data.word Data.Profile.p m) = true) 100 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `200 ≤ m < 300`, the stored pressure row holds the numerators of its 350 words
on the grid `2^-120`, rounded toward zero, and every slot is at most `2^125`. -/
theorem profilePr_range200 :
    RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profilePr m) (Data.word Data.Profile.p m) = true) 200 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `300 ≤ m < 400`, the stored pressure row holds the numerators of its 350 words
on the grid `2^-120`, rounded toward zero, and every slot is at most `2^125`. -/
theorem profilePr_range300 :
    RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profilePr m) (Data.word Data.Profile.p m) = true) 300 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Exact.Residual
