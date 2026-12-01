/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Kernel

/-!
# The coefficient rows 75 to 149 of the group 1 of the even interaction program

The literal rows are the rounded Laurent coefficients of the stored conversion rows, all below
`2 ^ 64` (`decide +kernel`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- For angular indices `75 ≤ l < 100`, group `1` of the stored Laurent coefficients equals
`lamRowSpec 1 l` and every coefficient magnitude is below `2^64` at scale `2^56`. -/
theorem evenLamLit1_check1_0 : ∀ l < 25,
    evenKernel.lam 1 (l + 75) =
      lamRowSpec 1 (l + 75) ∧ lamBoundOk 1 (l + 75) = true := by
  decide +kernel

/-- For angular indices `100 ≤ l < 125`, group `1` of the stored Laurent coefficients equals
`lamRowSpec 1 l` and every coefficient magnitude is below `2^64` at scale `2^56`. -/
theorem evenLamLit1_check1_1 : ∀ l < 25,
    evenKernel.lam 1 (l + 100) =
      lamRowSpec 1 (l + 100) ∧ lamBoundOk 1 (l + 100) = true := by
  decide +kernel

/-- For angular indices `125 ≤ l < 150`, group `1` of the stored Laurent coefficients equals
`lamRowSpec 1 l` and every coefficient magnitude is below `2^64` at scale `2^56`. -/
theorem evenLamLit1_check1_2 : ∀ l < 25,
    evenKernel.lam 1 (l + 125) =
      lamRowSpec 1 (l + 125) ∧ lamBoundOk 1 (l + 125) = true := by
  decide +kernel

/-- For `75 ≤ l < 150`, the stored Laurent rows of group `1` equal `lamRowSpec 1 l` and their
coefficient magnitudes at scale `2^56` are below `2^64`. -/
theorem evenLamLit1_check1 : ∀ l, 75 ≤ l → l < 150 →
    evenKernel.lam 1 l = lamRowSpec 1 l ∧
      lamBoundOk 1 l = true := by
  intro l h₁ h₂
  by_cases h0 : l < 100
  · have h := evenLamLit1_check1_0 (l - 75) (by omega)
    rwa [Nat.sub_add_cancel (show 75 ≤ l by omega)] at h
  by_cases h1 : l < 125
  · have h := evenLamLit1_check1_1 (l - 100) (by omega)
    rwa [Nat.sub_add_cancel (show 100 ≤ l by omega)] at h
  have h := evenLamLit1_check1_2 (l - 125) (by omega)
  rwa [Nat.sub_add_cancel (show 125 ≤ l by omega)] at h

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
