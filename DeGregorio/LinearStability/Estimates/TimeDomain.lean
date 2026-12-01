/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Estimates.TimeInteraction
public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.Coefficient

/-!
# Domains of the four time-interaction Young terms

A bounded measurable coefficient preserves finite weighted energy. Applying
the four Young inequalities to the absolute interaction proves its integrability
before integrating the signed estimate.
-/

@[expose] public section

open MeasureTheory

namespace DeGregorio.LinearStability

/-- Each of the four Young remainders is nonnegative. -/
theorem timeInteractionRemainder_nonneg
    {τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄)
    (hφ : 0 < φ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hσ : 0 < σ) :
    0 ≤ timeInteractionRemainder τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ := by
  unfold timeInteractionRemainder
  positivity

/-- The full interaction coefficient dominates its Young remainder. -/
theorem timeInteractionRemainder_le_coefficient
    {τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄)
    (hφ : 0 < φ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    timeInteractionRemainder τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ ≤
      timeInteractionCoefficient τ₁ τ₂ τ₃ τ₄ φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ := by
  apply le_add_of_nonneg_left
  positivity

/-- The same Young bound that estimates the integral also proves the absolute
integrability of the interaction density. -/
theorem integrable_interaction_of_young_domains
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {N q H₁ H₂ ω ωX φ w₁ w₂ σ k₁ k₂ Q₂ Q₃ : α → ℝ}
    {τ₁ τ₂ τ₃ τ₄ E Y : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄)
    (hE : 0 < E) (hY : 0 ≤ Y)
    (hmeas : AEStronglyMeasurable (fun x ↦ N x * q x * φ x) μ)
    (hweights : ∀ᵐ x ∂μ, 0 < φ x ∧ 0 < w₁ x ∧ 0 < w₂ x ∧ 0 < σ x)
    (hcoefficients : ∀ᵐ x ∂μ, 0 ≤ k₁ x ∧ 0 ≤ k₂ x ∧ 0 ≤ Q₂ x ∧ 0 ≤ Q₃ x)
    (hpoint : ∀ᵐ x ∂μ, |N x| ≤ |H₁ x| * k₁ x * E + |H₂ x| * k₂ x * E +
      Q₂ x * |ω x| * Y + Q₃ x * |ωX x| * Y)
    (hH₁ : Integrable (fun x ↦ H₁ x ^ 2 * w₁ x) μ)
    (hH₂ : Integrable (fun x ↦ H₂ x ^ 2 * w₂ x) μ)
    (hω : Integrable (fun x ↦ ω x ^ 2 * φ x) μ)
    (hωX : Integrable (fun x ↦ ωX x ^ 2 * σ x) μ)
    (hR : Integrable (fun x ↦ timeInteractionRemainder τ₁ τ₂ τ₃ τ₄
      (φ x) (w₁ x) (w₂ x) (σ x) (k₁ x) (k₂ x) (Q₂ x) (Q₃ x) *
        q x ^ 2 * φ x) μ) :
    Integrable (fun x ↦ N x * q x * φ x) μ := by
  apply (((((hH₁.const_mul (E * τ₁)).add (hH₂.const_mul (E * τ₂))).add
    (hω.const_mul (τ₃ / E * Y ^ 2))).add (hωX.const_mul (τ₄ / E * Y ^ 2))).add
      (hR.const_mul E)).mono' hmeas
  filter_upwards [hweights, hcoefficients, hpoint] with x hw hk hn
  have h := interaction_mul_le_young_density (N := |N x|) (q := |q x|)
    hτ₁ hτ₂ hτ₃ hτ₄ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    hE hY hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 (by simpa only [abs_abs] using hn)
  simpa only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hw.1, sq_abs] using h

end DeGregorio.LinearStability
