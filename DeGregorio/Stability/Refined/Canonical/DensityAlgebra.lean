/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.EnergyWeights.Profile
public import DeGregorio.Stability.Refined.Boundary

/-!
# Removing the origin poles from the refined derivative density

The profile and transport both vanish at zero. Their quotients by `x` give
a regular expression for `S₁`. The last transport term is nonpositive inside
the support when transport is nonnegative.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Set _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "D₂" => derivativeDampingCoefficient c₀ u₀ (deriv u₀) ψ (deriv ψ)

/-- Dividing the Hardy density by `ψ` leaves a regular origin quotient. -/
private theorem hardy_density_div_weight_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    ((10 / 9 : ℝ) / x ^ 2) / ψ x =
      -(1000 / 9 : ℝ) * (f₀ x / x) / (100 - x ^ 2) := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hf : f₀ x ≠ 0 := (interpolatedProfile_exactSlopes_neg hx).ne
  have hsq : 100 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  unfold derivativeEnergyWeight
  cas

/-- Exact normalized density in quotients regular at the origin. -/
theorem derivativeDensity_div_weight_eq_origin {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 10) :
    Refined.derivativeDensity D₂ ψ x / ψ x =
      (c₀ + deriv u₀ x) / 2 -
        (c₀ + u₀ x / x) / (f₀ x / x) * deriv f₀ x / 2 -
        (c₀ + u₀ x / x) / 2 -
        (c₀ + u₀ x / x) * x ^ 2 / (100 - x ^ 2) +
        1 / 60 - (1000 / 9 : ℝ) * (f₀ x / x) / (100 - x ^ 2) := by
  have hψ : ψ x ≠ 0 :=
    (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)).ne'
  have hx0 : x ≠ 0 := hx.1.ne'
  have hf : f₀ x ≠ 0 := (interpolatedProfile_exactSlopes_neg hx).ne
  have hm : x - 10 ≠ 0 := sub_ne_zero.mpr hx.2.ne
  have hp : x + 10 ≠ 0 := by linarith [hx.1]
  have hsq : 100 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hD := derivativeDampingCoefficient_exactSlopes_eq_quotients c₀ hx
  dsimp only at hD
  rw [Refined.derivativeDensity, add_div, mul_div_cancel_right₀ _ hψ,
    hardy_density_div_weight_eq hx, hD]
  unfold transportProfile
  cas

/-- An upper bound for the normalized density gives the weighted inequality. -/
theorem derivativeDensity_le_of_div_weight_le {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 10)
    (h : Refined.derivativeDensity D₂ ψ x / ψ x ≤ -(1 / 4 : ℝ)) :
    Refined.derivativeDensity D₂ ψ x ≤ -(1 / 4 : ℝ) * ψ x :=
  (div_le_iff₀
    (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx))).mp h

end DeGregorio.Stability.Refined.Canonical
