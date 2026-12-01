/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Estimates.SpatialNonlinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Boundedness of the spatial transport coefficients

The two endpoint formulas can each grow at the opposite boundary. Their minimum
remains bounded when the weight has a bounded logarithmic derivative measured
against the nearer endpoint. This bound supplies integrability of the spatial
energy densities. The sharper pointwise coefficients are retained in the energy
estimate itself.
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.LinearStability

/-- Nonnegative amplitude, trace and remainder bounds give a nonnegative
spatial transport coefficient. -/
theorem spatialNonlinearCoefficient_nonneg
    {a γ₀ γL A₀ AL R₀ RL L x w wX : ℝ}
    (ha : 0 ≤ a) (hγ₀ : 0 ≤ γ₀) (hγL : 0 ≤ γL)
    (hA₀ : 0 ≤ A₀) (hAL : 0 ≤ AL) (hR₀ : 0 ≤ R₀) (hRL : 0 ≤ RL) :
    0 ≤ spatialNonlinearCoefficient a γ₀ γL A₀ AL R₀ RL L x w wX := by
  unfold spatialNonlinearCoefficient endpointNonlinearCoefficient
  positivity

private theorem endpoint_coefficient_le
    {a γ A R d w wX Γ K H : ℝ}
    (ha : 0 ≤ a) (hΓ : 0 ≤ Γ) (hK : 0 ≤ K)
    (hγ : γ ≤ Γ) (hA : A ≤ K) (hR : R ≤ K)
    (hlog : |d * wX / (2 * w)| ≤ H) :
    endpointNonlinearCoefficient a γ A R d w wX ≤ (Γ + K) * (a + H) := by
  have hsum : |a + d * wX / (2 * w)| ≤ a + H :=
    (abs_add_le _ _).trans (by
      simpa only [abs_of_nonneg ha] using add_le_add (le_refl |a|) hlog)
  exact (endpointNonlinearCoefficient_le_of_bounds ha hΓ hK hγ hA hR hsum hlog).trans_eq
    (by ring)

/-- The nearer endpoint and a logarithmic weight bound give a finite uniform
majorant. This is useful for integral domains without replacing the spatial
coefficient in a sharp production estimate. -/
theorem spatialNonlinearCoefficient_le_of_logBound
    {a γ₀ γL A₀ AL R₀ RL L x w wX B Γ K : ℝ}
    (hx : x ∈ Ioo 0 L) (ha : 0 ≤ a) (hΓ : 0 ≤ Γ) (hK : 0 ≤ K)
    (hγ₀ : γ₀ ≤ Γ) (hγL : γL ≤ Γ)
    (hA₀ : A₀ ≤ K) (hAL : AL ≤ K) (hR₀ : R₀ ≤ K) (hRL : RL ≤ K)
    (hw : 0 < w) (hlog : min x (L - x) * |wX| ≤ B * w) :
    spatialNonlinearCoefficient a γ₀ γL A₀ AL R₀ RL L x w wX ≤
      (Γ + K) * (a + B / 2) := by
  have hnear : min x (L - x) * |wX| / (2 * w) ≤ B / 2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hw)).mpr
    convert hlog using 1
    ring
  rcases le_total x (L - x) with h | h
  · apply (min_le_left _ _).trans
    apply endpoint_coefficient_le ha hΓ hK hγ₀ hA₀ hR₀
    simpa only [abs_div, abs_mul, abs_of_pos hx.1,
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hw), min_eq_left h] using hnear
  · apply (min_le_right _ _).trans
    apply endpoint_coefficient_le ha hΓ hK hγL hAL hRL
    simpa only [abs_div, abs_mul, abs_of_neg (sub_neg.mpr hx.2),
      neg_sub, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hw), min_eq_right h] using hnear

end DeGregorio.LinearStability
