/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.RadRows
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.RadRows -- shake: keep

/-!
# The stored radial rows of the November profile are checked: the indices 400 to 699

## Motivation

Are the stored radial rows the coefficients of the authors' file, up to the rounding to the grid
`2^-120`?

## The idea

Yes. For each of the 245000 words the kernel decodes the binary64 word, rounds it toward zero on the
grid and compares with the stored slot, and it checks that the slot is at most `2^125`.

## Main results

* `profileRad_range400` (one example): the indices `400` to `499`.
* `profileRad_range500` (one example): the indices `500` to `599`.
* `profileRad_range600` (one example): the indices `600` to `699`.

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

/-- For the indices `400 ≤ m < 500`, the stored radial row holds the numerators of its 350 words on
the grid `2^-120`, rounded toward zero, and every slot is at most `2^125`. -/
theorem profileRad_range400 :
    RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profileRad m) (Data.word Data.Profile.u1 m) = true) 400 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `500 ≤ m < 600`, the stored radial row holds the numerators of its 350 words on
the grid `2^-120`, rounded toward zero, and every slot is at most `2^125`. -/
theorem profileRad_range500 :
    RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profileRad m) (Data.word Data.Profile.u1 m) = true) 500 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `600 ≤ m < 700`, the stored radial row holds the numerators of its 350 words on
the grid `2^-120`, rounded toward zero, and every slot is at most `2^125`. -/
theorem profileRad_range600 :
    RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profileRad m) (Data.word Data.Profile.u1 m) = true) 600 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Exact.Residual
