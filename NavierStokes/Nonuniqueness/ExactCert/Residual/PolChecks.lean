/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.PolChecks0
public import NavierStokes.Nonuniqueness.ExactCert.Residual.PolChecks1

/-!
# The stored polar rows of the November profile are checked

## Motivation

The polar component of the profile is not read from the file: it is the polar overwrite of the
radial coefficients by the divergence relation. Are the stored polar rows that overwrite, up to
rounding?

## The idea

Yes. For each of the 701 rows the kernel runs level 8's stencil test against the stored radial rows
and checks that every slot is at most `2^125`. The 8 checked ranges of the modules `PolChecks0` to
`PolChecks1` cover all 701 indices, and `CAS.Numerics.rangeAll_append` joins them.

## Main results

* `profilePol_check` (one example): the statement for all 701 indices.

## Relations

The test is level 8's `polarStencilCheck`, with `abs_polarOverwrite_sub_le_of_polarStencilCheck`;
`Residual.ProfileRows` draws the consequences.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- For all 701 indices, the stored polar row has slots of at most `2^125` and is within half a unit
of the polar overwrite of the radial rows. -/
theorem profilePol_check : ∀ m : Fin 701,
    guardCheck 350 (profilePol m) = true ∧
        polarStencilCheck 224 224 700 350 profileRad profilePol m = true := by
  have h0 : RangeAll (fun m : Fin 701 ↦
      guardCheck 350 (profilePol m) = true ∧
        polarStencilCheck 224 224 700 350 profileRad profilePol m = true)
      0 200 := rangeAll_append profilePol_range0 profilePol_range100
  have h1 : RangeAll (fun m : Fin 701 ↦
      guardCheck 350 (profilePol m) = true ∧
        polarStencilCheck 224 224 700 350 profileRad profilePol m = true)
      200 200 := rangeAll_append profilePol_range200 profilePol_range300
  have h2 : RangeAll (fun m : Fin 701 ↦
      guardCheck 350 (profilePol m) = true ∧
        polarStencilCheck 224 224 700 350 profileRad profilePol m = true)
      0 400 := rangeAll_append h0 h1
  have h3 : RangeAll (fun m : Fin 701 ↦
      guardCheck 350 (profilePol m) = true ∧
        polarStencilCheck 224 224 700 350 profileRad profilePol m = true)
      400 200 := rangeAll_append profilePol_range400 profilePol_range500
  have h4 : RangeAll (fun m : Fin 701 ↦
      guardCheck 350 (profilePol m) = true ∧
        polarStencilCheck 224 224 700 350 profileRad profilePol m = true)
      600 101 := rangeAll_append profilePol_range600 profilePol_range700
  have h5 : RangeAll (fun m : Fin 701 ↦
      guardCheck 350 (profilePol m) = true ∧
        polarStencilCheck 224 224 700 350 profileRad profilePol m = true)
      400 301 := rangeAll_append h3 h4
  have h6 : RangeAll (fun m : Fin 701 ↦
      guardCheck 350 (profilePol m) = true ∧
        polarStencilCheck 224 224 700 350 profileRad profilePol m = true)
      0 701 := rangeAll_append h2 h5
  exact forall_of_rangeAll h6

end NavierStokes.Nonuniqueness.Exact.Residual
