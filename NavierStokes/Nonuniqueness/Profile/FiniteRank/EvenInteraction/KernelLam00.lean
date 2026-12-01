/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Kernel

/-!
# The coefficient rows 0 to 74 of the group 0 of the even interaction program

The literal rows are the rounded Laurent coefficients of the stored conversion rows, all below
`2 ^ 64` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- For angular indices `0 ≤ l < 25`, group `0` of the stored Laurent coefficients equals
`lamRowSpec 0 l` and every coefficient magnitude is below `2^64` at scale `2^56`. -/
theorem evenLamLit0_check0_0 : ∀ l < 25,
    evenKernel.lam 0 (l + 0) =
      lamRowSpec 0 (l + 0) ∧ lamBoundOk 0 (l + 0) = true := by
  decide +kernel

/-- For angular indices `25 ≤ l < 50`, group `0` of the stored Laurent coefficients equals
`lamRowSpec 0 l` and every coefficient magnitude is below `2^64` at scale `2^56`. -/
theorem evenLamLit0_check0_1 : ∀ l < 25,
    evenKernel.lam 0 (l + 25) =
      lamRowSpec 0 (l + 25) ∧ lamBoundOk 0 (l + 25) = true := by
  decide +kernel

/-- For angular indices `50 ≤ l < 75`, group `0` of the stored Laurent coefficients equals
`lamRowSpec 0 l` and every coefficient magnitude is below `2^64` at scale `2^56`. -/
theorem evenLamLit0_check0_2 : ∀ l < 25,
    evenKernel.lam 0 (l + 50) =
      lamRowSpec 0 (l + 50) ∧ lamBoundOk 0 (l + 50) = true := by
  decide +kernel

/-- For `0 ≤ l < 75`, the stored Laurent rows of group `0` equal `lamRowSpec 0 l` and their
coefficient magnitudes at scale `2^56` are below `2^64`. -/
theorem evenLamLit0_check0 : ∀ l, 0 ≤ l → l < 75 →
    evenKernel.lam 0 l = lamRowSpec 0 l ∧
      lamBoundOk 0 l = true := by
  intro l h₁ h₂
  by_cases h0 : l < 25
  · have h := evenLamLit0_check0_0 (l - 0) (by omega)
    rwa [Nat.sub_add_cancel (show 0 ≤ l by omega)] at h
  by_cases h1 : l < 50
  · have h := evenLamLit0_check0_1 (l - 25) (by omega)
    rwa [Nat.sub_add_cancel (show 25 ≤ l by omega)] at h
  have h := evenLamLit0_check0_2 (l - 50) (by omega)
  rwa [Nat.sub_add_cancel (show 50 ≤ l by omega)] at h

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
