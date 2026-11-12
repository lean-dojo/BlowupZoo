/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Calculus from a resolvent identity

An operator family `R(t)` that satisfies an exact resolvent identity `R(t) - R(s) = R(t) (A(s) -
A(t)) R(s)` is locally bounded, continuous and differentiable wherever `A` is. The derivative is `-R
A' R`. This is the pattern of the identity `T(t)⁻¹ - T(s)⁻¹ = T(t)⁻¹ (T(s) - T(t)) T(s)⁻¹` in §3.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.ResolventCalculus

open scoped Topology

variable {R : Type*} [NormedRing R]

/-- If `Q - P = Q (M - N) P` and `‖M - N‖ ‖P‖ ≤ 1/2`, then `‖Q‖ ≤ 2 ‖P‖`. -/
private theorem local_norm_bound (P Q M N : R) (hres : Q - P = Q * ((M - N) * P))
    (hsmall : ‖M - N‖ * ‖P‖ ≤ 1 / 2) : ‖Q‖ ≤ 2 * ‖P‖ := by
  have hresnorm : ‖Q - P‖ ≤ ‖Q‖ * (‖M - N‖ * ‖P‖) := by
    rw [hres]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg Q))
  have hhalf : ‖Q - P‖ ≤ ‖Q‖ / 2 :=
    hresnorm.trans ((mul_le_mul_of_nonneg_left hsmall (norm_nonneg Q)).trans_eq (by ring))
  have htri : ‖Q‖ ≤ ‖Q - P‖ + ‖P‖ := by
    calc
      ‖Q‖ = ‖Q - P + P‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith

/-- The exact resolvent identity yields a local Lipschitz estimate using only the reference inverse
norm. -/
private theorem local_difference_bound (P Q M N : R) (hres : Q - P = Q * ((M - N) * P))
    (hsmall : ‖M - N‖ * ‖P‖ ≤ 1 / 2) :
    ‖Q - P‖ ≤ (2 * ‖P‖ ^ 2) * ‖M - N‖ := by
  have hQ := local_norm_bound P Q M N hres hsmall
  rw [hres]
  calc
    ‖Q * ((M - N) * P)‖ ≤ ‖Q‖ * (‖M - N‖ * ‖P‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg Q))
    _ ≤ (2 * ‖P‖) * (‖M - N‖ * ‖P‖) :=
      mul_le_mul_of_nonneg_right hQ (mul_nonneg (norm_nonneg _) (norm_nonneg P))
    _ = _ := by ring

/-- Continuity of the coefficient operator implies continuity of resolvents. -/
theorem continuousAt_of_resolvent {α : Type*} [TopologicalSpace α] (P M : α → R)
    (hres : ∀ s t, P s - P t = P s * ((M t - M s) * P t)) (t : α)
    (hM : ContinuousAt M t) : ContinuousAt P t := by
  have hdelta : Filter.Tendsto (fun s ↦ ‖M t - M s‖) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hM.const_sub (M t)).norm
  have hsmall : ∀ᶠ s in 𝓝 t, ‖M t - M s‖ * ‖P t‖ ≤ 1 / 2 := by
    have hlim : Filter.Tendsto (fun s ↦ ‖M t - M s‖ * ‖P t‖) (𝓝 t) (𝓝 0) := by
      simpa only [zero_mul] using hdelta.mul_const ‖P t‖
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hbound : ∀ᶠ s in 𝓝 t, ‖P s - P t‖ ≤ (2 * ‖P t‖ ^ 2) * ‖M t - M s‖ :=
    hsmall.mono fun s hs ↦ local_difference_bound (P t) (P s) (M t) (M s) (hres s t) hs
  have hlim : Filter.Tendsto (fun s ↦ (2 * ‖P t‖ ^ 2) * ‖M t - M s‖) (𝓝 t) (𝓝 0) := by
    simpa only [mul_zero] using hdelta.const_mul (2 * ‖P t‖ ^ 2)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

end Euler.ResolventCalculus
