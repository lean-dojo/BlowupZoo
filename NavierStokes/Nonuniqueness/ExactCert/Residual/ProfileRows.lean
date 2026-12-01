/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.RadChecks
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SwChecks
public import NavierStokes.Nonuniqueness.ExactCert.Residual.PrChecks
public import NavierStokes.Nonuniqueness.ExactCert.Residual.PolChecks

/-!
# The data rows of the November profile stand for its coefficients

## Motivation

The residual program reads the profile as four families of packed rows. What do the kernel checks of
the rows say about the coefficients of the profile?

## The idea

Each family is packed data of the program: the rows fit their slots, because they are read through a
mask, and every slot is at most `2^125`, by the guard. The exact values of the words of the radial,
swirl and pressure arrays are within `2^-120` of the rows, and the polar rows pass the stencil test.

## Main results

All for one example, the November profile with 700 radial and 350 angular modes.

* `packedData_profileRad`, `packedData_profilePol`, `packedData_profileSw`, `packedData_profilePr`.
* `abs_u1_sub_profileRad_le`, `abs_u3_sub_profileSw_le`, `abs_p_sub_profilePr_le`: the values of the
  words against the rows.
* `profilePol_stencil`: the stencil test of every polar row.

## Relations

These are the hypotheses `hrad`, `hpol`, `hsw`, `hpr`, `hRr`, `hSr`, `hPr` and `hstencil` of
`ThetaTables.Sound.compactifiedResidualEnergy_le_of_rowChecks`. Level 8 has them for its refined
candidate in `Profile/RefinedResidualCandidate.lean`.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- The 700 stored radial rows are packed data of the program. -/
theorem packedData_profileRad : PackedData 350 700 profileRad :=
  packedData_of_guardCheck (fun _ _ ↦ slot_lt _ _ _)
    fun m hm ↦ guardCheck_of_dataCheck (profileRad_check ⟨m, hm⟩)

/-- The exact values of the words of `u1` are within `2^-120` of the stored radial rows. -/
theorem abs_u1_sub_profileRad_le (m : Fin 700) (l : Fin 350) :
    |((Data.value Data.Profile.u1 m l : ℚ) : ℝ) -
        ((dataArray 350 700 profileRad m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 :=
  abs_value_sub_dataArray_le (word := Data.word Data.Profile.u1)
    (fun m hm ↦ profileRad_check ⟨m, hm⟩) m l

/-- The 700 stored swirl rows are packed data of the program. -/
theorem packedData_profileSw : PackedData 350 700 profileSw :=
  packedData_of_guardCheck (fun _ _ ↦ slot_lt _ _ _)
    fun m hm ↦ guardCheck_of_dataCheck (profileSw_check ⟨m, hm⟩)

/-- The exact values of the words of `u3` are within `2^-120` of the stored swirl rows. -/
theorem abs_u3_sub_profileSw_le (m : Fin 700) (l : Fin 350) :
    |((Data.value Data.Profile.u3 m l : ℚ) : ℝ) -
        ((dataArray 350 700 profileSw m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 :=
  abs_value_sub_dataArray_le (word := Data.word Data.Profile.u3)
    (fun m hm ↦ profileSw_check ⟨m, hm⟩) m l

/-- The 700 stored pressure rows are packed data of the program. -/
theorem packedData_profilePr : PackedData 350 700 profilePr :=
  packedData_of_guardCheck (fun _ _ ↦ slot_lt _ _ _)
    fun m hm ↦ guardCheck_of_dataCheck (profilePr_check ⟨m, hm⟩)

/-- The exact values of the words of `p` are within `2^-120` of the stored pressure rows. -/
theorem abs_p_sub_profilePr_le (m : Fin 700) (l : Fin 350) :
    |((Data.value Data.Profile.p m l : ℚ) : ℝ) -
        ((dataArray 350 700 profilePr m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 :=
  abs_value_sub_dataArray_le (word := Data.word Data.Profile.p)
    (fun m hm ↦ profilePr_check ⟨m, hm⟩) m l

/-- The 701 stored polar rows are packed data of the program. -/
theorem packedData_profilePol : PackedData 350 (700 + 1) profilePol :=
  packedData_of_guardCheck (fun _ _ ↦ slot_lt _ _ _)
    fun m hm ↦ (profilePol_check ⟨m, hm⟩).1

/-- Every stored polar row passes the stencil test against the radial rows. -/
theorem profilePol_stencil (m : Fin (700 + 1)) :
    polarStencilCheck 224 224 700 350 profileRad profilePol m = true :=
  (profilePol_check m).2

end NavierStokes.Nonuniqueness.Exact.Residual
