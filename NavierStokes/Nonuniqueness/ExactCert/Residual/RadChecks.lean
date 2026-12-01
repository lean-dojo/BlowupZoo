/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.RadChecks0
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RadChecks1

/-!
# The stored radial rows of the November profile are checked

## Motivation

Are the stored radial rows the coefficients of the authors' file, up to the rounding to the grid
`2^-120`?

## The idea

Yes. For each of the 245000 words the kernel decodes the binary64 word, rounds it toward zero on the
grid and compares with the stored slot, and it checks that the slot is at most `2^125`. The 7
checked ranges of the modules `RadChecks0` to `RadChecks1` cover all 700 indices, and
`CAS.Numerics.rangeAll_append` joins them.

## Main results

* `profileRad_check` (one example): the statement for all 700 indices.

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

/-- For all 700 indices, the stored radial row holds the numerators of its 350 words on the grid
`2^-120`, rounded toward zero, and every slot is at most `2^125`. -/
theorem profileRad_check : ∀ m : Fin 700,
    dataCheck 350 (profileRad m) (Data.word Data.Profile.u1 m) = true := by
  have h0 : RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profileRad m) (Data.word Data.Profile.u1 m) = true)
      100 200 := rangeAll_append profileRad_range100 profileRad_range200
  have h1 : RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profileRad m) (Data.word Data.Profile.u1 m) = true)
      0 300 := rangeAll_append profileRad_range0 h0
  have h2 : RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profileRad m) (Data.word Data.Profile.u1 m) = true)
      300 200 := rangeAll_append profileRad_range300 profileRad_range400
  have h3 : RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profileRad m) (Data.word Data.Profile.u1 m) = true)
      500 200 := rangeAll_append profileRad_range500 profileRad_range600
  have h4 : RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profileRad m) (Data.word Data.Profile.u1 m) = true)
      300 400 := rangeAll_append h2 h3
  have h5 : RangeAll (fun m : Fin 700 ↦
      dataCheck 350 (profileRad m) (Data.word Data.Profile.u1 m) = true)
      0 700 := rangeAll_append h1 h4
  exact forall_of_rangeAll h5

end NavierStokes.Nonuniqueness.Exact.Residual
