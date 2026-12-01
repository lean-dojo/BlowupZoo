/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Amplification.Stability.Perturbation

public import Euler.Amplification.Frame.Bridge
import Euler.Analysis.Calculus.ClosedIntervalDerivativeExtension

/-!
# Stability with an initial discrepancy

The relative stability estimate of §4.5 allows an initial velocity discrepancy. The contribution
of the neighbor data stays in the estimate `scalarODE_perturbed_sub_le`. The perturbed velocity
need not have the center initial data.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 4 and 5.3.
-/

public section

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketBridge Euler.PacketGrowth Euler.PacketPerturbation
  Euler.ClosedIntervalDerivativeExtension

/-- The velocity difference is bounded by the initial discrepancy and the coefficient error. For
one-sided derivatives on `[0,T]` and relative error `eΘ¹²` with `6eΘ¹⁵ ≤ 1`, the distance of
`(V,-U)` to a solution `(Z,Z₁)` of (4.21) is at most `F(t)` times the sum of `7` times the initial
distance and `42eΘ¹⁵` times the initial size. -/
theorem velocity_difference_bound_within
    {σ Θ T e : ℝ} {F F₁ Z Z₁ U U₁ V V₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 < T) (hT : T ≤ Θ) (he : 0 ≤ e) (hsmall : 6 * e * Θ ^ 15 ≤ 1)
    (hF : ∀ t, 0 ≤ t → HasDerivAt F (F₁ t) t)
    (hfluxF : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * F₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * F t) t)
    (hF0 : F 0 = 1) (hF₁0 : 0 ≤ F₁ 0)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (U₁ t) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (V₁ t) (Icc 0 T) t)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (herror : ∀ t ∈ Icc 0 T,
      |U₁ t - idealVelocityFirst (σ ^ 2) t (U t) (V t)| + |V₁ t + U t| ≤
        (e * Θ ^ 12) * (|U t| + |V t|)) :
    ∀ t ∈ Icc 0 T, |V t-Z t|+|U t+Z₁ t| ≤
      7*F t*(|V 0-Z 0|+|U 0+Z₁ 0|)+42*e*Θ^15*F t*(|V 0|+|U 0|) := by
  obtain ⟨U', hUeq, hU'⟩ := exists_extension hT0 hU
  obtain ⟨V', hVeq, hV'⟩ := exists_extension hT0 hV
  intro t ht
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
  have hδ : 0 ≤ e*Θ^12 := by positivity
  have hs : 3*(e*Θ^12)*Θ^2*(T-0) ≤ 1/2 := by
    nlinarith only [hsmall, mul_le_mul_of_nonneg_left hT (show 0 ≤ 3*e*Θ^14 by positivity)]
  have hh := scalarODE_perturbed_sub_le
    (f := fun t ↦ V₁ t+U' t) (g := fun t ↦ -U₁ t+idealVelocityFirst (σ^2) t (U' t) (V' t))
    hσ hσsmall hΘ le_rfl hT hδ hs hF hfluxF hF0 hF₁0
    (fun t ht ↦ (velocity_scalar_flux (β := σ^2) (hU' t ht) (hV' t ht)).1)
    (fun t ht ↦ (velocity_scalar_flux (β := σ^2) (hU' t ht) (hV' t ht)).2) hZ hfluxZ
    (fun t ht ↦ show |V₁ t+U' t|+|-U₁ t+idealVelocityFirst (σ^2) t (U' t) (V' t)| ≤
        (e*Θ^12)*(|V' t|+|-U' t|) by
      rw [neg_add_eq_sub, abs_sub_comm, abs_neg, hUeq ht, hVeq ht]
      linarith only [herror t ht]) t ht
  have habs (x y : ℝ) : |-x-y| = |x+y| := by rw [show -x-y = -(x+y) by ring, abs_neg]
  simp only [weight_zero, one_pow, mul_one, hF0, div_one, sub_zero, habs, abs_neg, hUeq ht,
    hVeq ht, hUeq h0, hVeq h0] at hh
  have hFt := (scalarODE_global_positive hF hfluxF hF0 hF₁0 t ht.1).le
  have htime := mul_le_mul_of_nonneg_left (ht.2.trans hT)
    (show 0 ≤ 42*e*Θ^14*F t*(|V 0|+|U 0|) by positivity)
  linarith only [hh, htime]

/-- Converting the retained initial discrepancy to the source's neighbor
normalization costs no additional power of `Θ`. -/
theorem neighbor_initial_error_bound
    {Θ e η lam Ft u₀ v₀ L : ℝ}
    (hΘ : 1 ≤ Θ) (he : 0 ≤ e) (hlam : 0 ≤ lam) (hFt : 0 ≤ Ft)
    (hi : |v₀ - 1| + |u₀ + lam| ≤ η)
    (hb : L ≤ 7 * Ft * (|v₀ - 1| + |u₀ + lam|) + 42 * e * Θ ^ 15 * Ft * (|v₀| + |u₀|)) :
    L ≤ (7*η+42*e*Θ^15*(1+lam+η))*Ft := by
  have hv := abs_add_le (v₀-1) 1
  have hu := abs_add_le (u₀+lam) (-lam)
  simp only [sub_add_cancel, abs_one, add_neg_cancel_right, abs_neg, abs_of_nonneg hlam] at hv hu
  have hnorm : |v₀|+|u₀| ≤ 1+lam+η := by linarith only [hv, hu, hi]
  have h1 := mul_le_mul_of_nonneg_left hi (show 0 ≤ 7*Ft by positivity)
  have h2 := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 42*e*Θ^15*Ft by positivity)
  nlinarith only [hb, h1, h2]

end Euler.PacketMovingFrame
