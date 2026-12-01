/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Amplification.Stability.Perturbation
import Euler.Analysis.Calculus.ClosedIntervalDerivativeExtension

public import Euler.Amplification.Frame.Bridge

/-!
# Relative propagator for velocity states

On every subinterval of `[0,Θ]` a velocity state close to the ideal system
grows at most like a reference solution `F` of (4.21) with `F(0) = 1` and `F′(0) ≥ 0`, up to the
factor `40Θ⁸`. The estimate is stated for one-sided derivatives on the whole horizon.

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

/-- The propagator bound on all subintervals of `[0,T]`, for one-sided derivatives. A velocity
state whose error from the ideal system is at most `eΘ¹²(|U|+|V|)`, with `6eΘ¹⁵ ≤ 1`, grows by at
most `40Θ⁸ F(t)/F(s)` from `s` to `t`. -/
theorem velocity_propagator_bound_within
    {σ Θ T e : ℝ} {F F₁ U U₁ V V₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 < T) (hT : T ≤ Θ) (he : 0 ≤ e) (hsmall : 6 * e * Θ ^ 15 ≤ 1)
    (hF : ∀ x, 0 ≤ x → HasDerivAt F (F₁ x) x)
    (hfluxF : ∀ x, 0 ≤ x → HasDerivAt (fun u ↦ (1 + (σ ^ 2 * u ^ 2) ^ 2) * F₁ u)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * x ^ 2)) * F x) x)
    (hF0 : F 0 = 1) (hF₁0 : 0 ≤ F₁ 0)
    (hU : ∀ x ∈ Icc 0 T, HasDerivWithinAt U (U₁ x) (Icc 0 T) x)
    (hV : ∀ x ∈ Icc 0 T, HasDerivWithinAt V (V₁ x) (Icc 0 T) x)
    (herror : ∀ x ∈ Icc 0 T,
      |U₁ x - idealVelocityFirst (σ ^ 2) x (U x) (V x)| + |V₁ x + U x| ≤ (e * Θ ^ 12) *
          (|U x| + |V x|)) :
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      |U t|+|V t| ≤ 40*Θ^8*(F t/F s)*(|U s|+|V s|) := by
  obtain ⟨U', hUeq, hU'⟩ := exists_extension hT0 hU
  obtain ⟨V', hVeq, hV'⟩ := exists_extension hT0 hV
  intro s t hs hst ht
  have hsub : Icc s t ⊆ Icc 0 T := fun x hx ↦ ⟨hs.trans hx.1, hx.2.trans ht⟩
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hδ : 0 ≤ e*Θ^12 := by positivity
  have hts : 0 ≤ t-s := sub_nonneg.mpr hst
  have hsmall' : 3*(e*Θ^12)*Θ^2*(t-s) ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left (show t-s ≤ Θ by linarith only [ht, hT, hs])
      (show 0 ≤ 3*e*Θ^14 by positivity)
    nlinarith only [hh, hsmall]
  have hb := scalarODE_perturbed_sub_le (Z := fun _ ↦ 0) (Z₁ := fun _ ↦ 0)
    (f := fun x ↦ V₁ x+U' x) (g := fun x ↦ -U₁ x+idealVelocityFirst (σ^2) x (U' x) (V' x))
    hσ hσsmall hΘ hs (ht.trans hT) hδ hsmall' hF hfluxF hF0 hF₁0
    (fun x hx ↦ (velocity_scalar_flux (β := σ^2) (hU' x (hsub hx)) (hV' x (hsub hx))).1)
    (fun x hx ↦ (velocity_scalar_flux (β := σ^2) (hU' x (hsub hx)) (hV' x (hsub hx))).2)
    (fun x _ ↦ hasDerivAt_const x 0) (fun x _ ↦ by simpa using hasDerivAt_const x (0 : ℝ))
    (fun x hx ↦ show |V₁ x+U' x|+|-U₁ x+idealVelocityFirst (σ^2) x (U' x) (V' x)| ≤
        (e*Θ^12)*(|V' x|+|-U' x|) by
      rw [neg_add_eq_sub, abs_sub_comm, abs_neg, hUeq (hsub hx), hVeq (hsub hx)]
      linarith only [herror x (hsub hx)]) t ⟨hst, le_rfl⟩
  simp only [sub_zero, abs_neg, hUeq htT, hVeq htT, hUeq hsT, hVeq hsT] at hb
  have hFp := scalarODE_global_positive hF hfluxF hF0 hF₁0
  have hratio : 0 ≤ F t/F s := (div_pos (hFp t (hs.trans hst)) (hFp s hs)).le
  have hcoef : 7*weight σ s^2 ≤ 20*Θ^8 := by
    nlinarith only [weight_sq_le hσ.le hσsmall hΘ hs (hst.trans (ht.trans hT)),
      pow_le_pow_right₀ hΘ (by decide : 2 ≤ 8), sq_nonneg Θ]
  have hstate : |V s|+|U s|+6*(e*Θ^12)*Θ^2*(t-s)*(|V s|+|U s|) ≤ 2*(|V s|+|U s|) := by
    nlinarith only [hsmall', mul_nonneg (sub_nonneg.mpr hsmall') (add_nonneg (abs_nonneg (V s))
      (abs_nonneg (U s)))]
  calc |U t|+|V t| = |V t|+|U t| := add_comm _ _
    _ ≤ 7*weight σ s^2*(F t/F s)*(|V s|+|U s|+6*(e*Θ^12)*Θ^2*(t-s)*(|V s|+|U s|)) := hb
    _ ≤ 20*Θ^8*(F t/F s)*(2*(|V s|+|U s|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hcoef hratio) hstate (by positivity) (by positivity)
    _ = _ := by ring

end Euler.PacketMovingFrame
