/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Amplification.Growth.Ideal

import Euler.Original.Amplification.Stability.Consequences
public import Euler.Original.Amplification.Stability.Relative
import Euler.Original.Amplification.Frame.RaySystem
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Exponential suppression of early amplitudes

This is the scalar comparison behind (4.12) in Claim 3 of Proposition 4.1 of the Euler paper.
A solution `(U, V)` that stays within `δ (1 + λ) V0` of the ideal solution `Vλ` of (4.21) on
`[0, T]`, with `T ≥ 1/σ`, has `V T > 0`, and on the initial interval `[0, 1]` its size is at
most `84 e⁹ Θ exp (-1/(4σ))` times `V T`. The lower bound `Vλ ≥ c (1 + λ) V0` of (4.26), with
`c = 625739/1000000`, removes the initial slope `λ` from the estimate.

## Main results

* `Euler.PacketStage.early_forward_exponential_suppression`: amplitudes before scaled time one
  are exponentially small compared with the target amplitude.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.1, 4.3 and 4.5; Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

section

open Set

namespace Euler.PacketStage

open Real Euler.PacketGrowth Euler.PacketFrameStability

/-- Early forward amplitudes are exponentially small relative to target
amplitude, with the initial slope cancelling from the estimate. This is
the scalar comparison behind (4.12) in Claim 3 of Proposition 4.1: the
target amplitude is at least `exp (1/(4σ))` times a polynomial factor, while
amplitudes on `[0,1]` stay bounded. -/
theorem early_forward_exponential_suppression
    {σ Θ T lam δ : ℝ} {F F₁ Z Z₁ U V : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hT : T ≤ Θ)
    (hTtarget : 1 / σ ≤ T) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hδsmall : 2 * (1000000 / 625739) * δ ≤ 1)
    (hF : ∀ t, HasDerivAt F (F₁ t) t) (hZ : ∀ t, HasDerivAt Z (Z₁ t) t)
    (hfluxF : ∀ t, HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * F₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * F t) t)
    (hfluxZ : ∀ t, HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam)
    (herror : ∀ t ∈ Icc 0 T, |V t - Z t| + |U t + Z₁ t| ≤ δ * (1 + lam) * F t) :
    0 < V T ∧ ∀ s ∈ Icc 0 1,
      (|U s| + |V s|) / V T ≤ 84 * exp 9 * Θ * exp (-(1 / (4 * σ))) := by
  have hσne : σ ≠ 0 := ne_of_gt hσ
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity : 0 < 1 / σ) hTtarget
  have hx : 1 ≤ σ * T := by linarith [(div_le_iff₀ hσ).mp hTtarget]
  have hT1 : 1 ≤ T := by nlinarith only [hx, hσ, hσsmall, hTpos]
  have hxpos : 0 < σ * T := by positivity
  have hF₁0pos : 0 ≤ F₁ 0 := by rw [hF₁0]
  have hZ₁0pos : 0 ≤ Z₁ 0 := by rw [hZ₁0]; exact hlam
  have hZpos := scalarODE_global_positive hσ hσsmall (fun t _ ↦ hZ t)
    (fun t _ ↦ hfluxZ t) hZ0 hZ₁0pos T hTpos.le
  have hC : (1000000 / 625739 : ℝ) ≤ 2 * exp 6 := by cega
  have hc := scalarODE_relative_state_consequences hσ hσsmall hlam hT1 hδ hδsmall
    (fun t _ ↦ hF t) (fun t _ ↦ hZ t) (fun t _ ↦ hfluxF t) (fun t _ ↦ hfluxZ t)
    hF0 hF₁0 hZ0 hZ₁0 (herror T ⟨hTpos.le, le_rfl⟩)
  have hVpos := hc.1
  have hVlower : Z T / 2 ≤ V T := by
    have hh := (abs_le.mp hc.2.1).1
    have hratio : (1 : ℝ) / 2 ≤ V T / Z T := by nlinarith only [hh, hδsmall]
    have hm := (le_div_iff₀ hZpos).mp hratio
    nlinarith only [hm]
  have hZlower := scalarODE_slope_uniform_lower_rational hσ hσsmall hlam
    (fun t _ ↦ hF t) (fun t _ ↦ hZ t) (fun t _ ↦ hfluxF t) (fun t _ ↦ hfluxZ t)
    hF0 hF₁0 hZ0 hZ₁0 T hT1
  have hgrowth := scalarODE_endpoint_exponential (sq_pos_of_pos hσ)
    (by nlinarith only [hσ, hσsmall] : σ ^ 2 ≤ 1 / 16)
    (fun t _ ↦ hF t) (fun t _ ↦ hfluxF t) hF0 hF₁0pos
  rw [sqrt_sq hσ.le] at hgrowth
  have hpost := (scalarODE_post_inversion_lower hσ hσsmall
    (fun t _ ↦ hF t) (fun t _ ↦ hfluxF t) hF0 hF₁0pos (σ * T) hx).1
  rw [mul_div_cancel_left₀ T hσne] at hpost
  have hFtarget : exp (1 / (4 * σ)) ≤ (σ * T) * F T := by
    have hh := (div_le_iff₀ hxpos).mp hpost
    nlinarith only [hgrowth, hh]
  have hZscaled : (1 + lam) * F T ≤ 2 * exp 6 * Z T := by
    linarith only [hZlower, hZpos.le, mul_le_mul_of_nonneg_right hC hZpos.le]
  have htarget : (1 + lam) * exp (1 / (4 * σ)) ≤ 4 * exp 6 * (σ * T) * V T := by
    have h₁ := mul_le_mul_of_nonneg_left hFtarget (by positivity : 0 ≤ 1 + lam)
    have h₂ := mul_le_mul_of_nonneg_left hZscaled hxpos.le
    have h₃ := mul_le_mul_of_nonneg_left hVlower (by positivity : 0 ≤ 4 * exp 6 * (σ * T))
    nlinarith only [h₁, h₂, h₃]
  refine ⟨hVpos, ?_⟩
  intro s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hT1⟩
  have hFpos := scalarODE_global_positive hσ hσsmall (fun t _ ↦ hF t)
    (fun t _ ↦ hfluxF t) hF0 hF₁0pos s hs.1
  have hFsmall := scalarODE_zero_slope_prefix_upper hσ hσsmall
    (fun t _ ↦ hF t) (fun t _ ↦ hfluxF t) hF0 hF₁0 s hs
  have hZstate := scalarODE_relative_propagator hσ hσsmall (by norm_num : (1 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 0) hs.1 hs.2
    (fun t _ ↦ hF t) (fun t _ ↦ hfluxF t) hF0 hF₁0 (fun t _ ↦ hZ t) (fun t _ ↦ hfluxZ t)
  simp only [hF0, hZ0, hZ₁0, one_pow, div_one, abs_one, abs_of_nonneg hlam, mul_one] at hZstate
  have hδ1 : δ ≤ 1 := by linarith only [hδsmall, hδ]
  have hUtri : |U s| ≤ |U s + Z₁ s| + |Z₁ s| := by simpa using abs_add_le (U s + Z₁ s) (-Z₁ s)
  have hVtri := abs_sub_abs_le_abs_sub (V s) (Z s)
  have hnorm : |U s| + |V s| ≤ 21 * exp 3 * (1 + lam) := by
    have herr := herror s hsT
    have hmδ := mul_le_mul_of_nonneg_right hδ1 (by positivity : 0 ≤ (1 + lam) * F s)
    have hmF := mul_le_mul_of_nonneg_right hFsmall (by positivity : 0 ≤ 21 * (1 + lam))
    nlinarith only [hUtri, hVtri, herr, hZstate, hmδ, hmF]
  have hscaled := mul_le_mul_of_nonneg_left htarget
    (by positivity : 0 ≤ 21 * exp 3 * exp (-(1 / (4 * σ))))
  have hexpCancel : exp (-(1 / (4 * σ))) * exp (1 / (4 * σ)) = 1 := by cas
  have hexp9 : exp (9 : ℝ) = exp 3 * exp 6 := by rw [← exp_add]; norm_num
  have hscaled' : 21 * exp 3 * (1 + lam) ≤ 84 * exp 9 * (σ * T) * exp (-(1 / (4 * σ))) * V T := by
    rw [hexp9]
    linear_combination hscaled - 21 * exp 3 * (1 + lam) * hexpCancel
  have hxΘ : σ * T ≤ Θ := by
    have hm := mul_le_mul_of_nonneg_right (show σ ≤ 1 by linarith) hTpos.le
    nlinarith only [hm, hT]
  have hmΘ := mul_le_mul_of_nonneg_right hxΘ
    (by positivity : 0 ≤ 84 * exp 9 * exp (-(1 / (4 * σ))) * V T)
  apply (div_le_iff₀ hVpos).mpr
  nlinarith only [hnorm, hscaled', hmΘ]

end Euler.PacketStage

end

end
