/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Amplification.Frame
public import Euler.Original.Amplification.Stability.Neighbor.Controlled

/-!
# Stability estimates for a neighboring physical primary

The stage family carries, next to the center primary, neighboring primaries whose initial ray and
velocity differ from the center ones by the discrepancy `e = 16(εΘ(4G)²+d)`. The moving frame of
the center primary is used for all of them, so the neighbor's matrix perturbation enters the
parent error `E`. `physical_neighbor_stage_references` runs the scaled system of §4.3 for such a
neighbor: the ray stays within `800eΘ⁵` of the ideal ray (4.18), tangency is preserved, and the
velocity is compared with the reference solutions `F` and `Z` of the scalar equation (4.21). The
relative bounds on `[1,T]` are the stability estimate (4.28) of §4.5, with the constant
`neighborStabilityConstant`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.3 and 4.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2, 3.2, 4 and 5.3.
-/

public section

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketNormalizedPrimary Euler.PacketRay InnerProductSpace ContinuousLinearMap

/-- For a neighboring primary with initial discrepancy `e = 16(εΘ(4G)²+d)` and smallness
`10⁶·neighborStabilityConstant·e·Θ⁴⁰ ≤ 1`, the scaled ray satisfies (4.18) and tangency holds on
`[0,T]`, and there are solutions `F` (zero slope) and `Z` (slope `λ`) of the scalar equation
(4.21) such that the velocity stays within `4·10⁸ eΘ²⁹(1+λ)F` of `(−Z′, Z)`. On `[1,T]` the
component `V` is positive, `V/Z = 1 + O(eΘ²⁹)` and `U/V = −Z′/Z + O(eΘ²⁹)`, as in (4.28). -/
theorem physical_neighbor_stage_references
    {B B₁ M E : ℝ → ℝ^3 →L[ℝ] ℝ^3} {m v r w : ℝ → ℝ^3}
    {c s₀ t₀ a ε σ Θ T G d lam : ℝ} {S : Set ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hT0 : 0 < T) (hT : T ≤ Θ)
    (ha : 1 / 2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hs₀ : s₀ ≠ 0) (hlam : 0 ≤ lam)
    (hsmall : 1000000 * neighborStabilityConstant * (16 * (ε * Θ * (4 * G) ^ 2 + d)) * Θ ^ 40 ≤ 1)
    (hmap : MapsTo (physicalTime t₀ a ε) (Icc 0 Θ) S)
    (hMc : ContinuousOn M S)
    (hBd : ∀ t ∈ S, HasDerivWithinAt B (B₁ t) S t)
    (hmd : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hvd : ∀ t ∈ S, HasDerivWithinAt v (-(B t) (v t) +
      (2 * ⟪m t, (B t) (v t)⟫_ℝ / ‖m t‖ ^ 2) • m t) S t)
    (hrd : ∀ t ∈ S, HasDerivWithinAt r (-(M t).adjoint (r t)) S t)
    (hwd : ∀ t ∈ S, HasDerivWithinAt w (-(M t) (w t) +
      (2 * ⟪r t, (M t) (w t)⟫_ℝ / ‖r t‖ ^ 2) • r t) S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t, v t⟫_ℝ = 0) (hrw0 : ⟪r t₀, w t₀⟫_ℝ = 0)
    (hB : ∀ t ∈ S, ‖B t‖ ≤ G) (hB₁ : ∀ t ∈ S, ‖B₁ t‖ ≤ G ^ 2)
    (hE : ∀ t ∈ S, ‖E t‖ ≤ d)
    (hparent : ∀ t ∈ S, M t = B t +
      primaryShear c m v t • rankOne ℝ (unit (v t)) (unit (m t)) + E t)
    (hb0 : rescaledFrame B m v t₀ a ε 0 0 1 = a)
    (hk0 : rescaledFrame B m v t₀ a ε 0 2 1 = a * σ ^ 2)
    (hh0 : rescaledShear c m v t₀ a ε 0 = a / ε ^ 2)
    (hrInitial : norm3 (scaledRay m v r s₀ t₀ a ε 0 0) (scaledRay m v r s₀ t₀ a ε 0 1)
      (scaledRay m v r s₀ t₀ a ε 0 2 - 1) ≤ 16 * (ε * Θ * (4 * G) ^ 2 + d))
    (hvelocityInitial : |scaledVelocity m v w t₀ a ε 0 1 - 1| +
      |scaledVelocity m v w t₀ a ε 0 0 + lam| ≤ 16 * (ε * Θ * (4 * G) ^ 2 + d)) :
    let e := 16*(ε*Θ*(4*G)^2+d)
    let U := fun τ ↦ scaledVelocity m v w t₀ a ε τ 0
    let V := fun τ ↦ scaledVelocity m v w t₀ a ε τ 1
    (∀ τ ∈ Icc 0 T,
      norm3 (scaledRay m v r s₀ t₀ a ε τ 0-σ^2*τ^2)
        (scaledRay m v r s₀ t₀ a ε τ 1+2*σ^2*τ)
        (scaledRay m v r s₀ t₀ a ε τ 2-1) ≤ 800*e*Θ^5 ∧
      1/2 ≤ scaledRay m v r s₀ t₀ a ε τ 2 ∧
      ⟪r (physicalTime t₀ a ε τ), w (physicalTime t₀ a ε τ)⟫_ℝ = 0) ∧
    ∃ F F₁ Z Z₁ : ℝ → ℝ,
      F 0 = 1 ∧ F₁ 0 = 0 ∧ Z 0 = 1 ∧ Z₁ 0 = lam ∧
      (∀ t, HasDerivAt F (F₁ t) t) ∧ (∀ t, HasDerivAt Z (Z₁ t) t) ∧
      (∀ t, HasDerivAt (fun s ↦ (1+(σ^2*s^2)^2)*F₁ s)
        (2*(1-σ^2*(σ^2*t^2))*F t) t) ∧
      (∀ t, HasDerivAt (fun s ↦ (1+(σ^2*s^2)^2)*Z₁ s)
        (2*(1-σ^2*(σ^2*t^2))*Z t) t) ∧
      (∀ t ∈ Icc 0 T, |V t-Z t|+|U t+Z₁ t| ≤ 400000000*e*Θ^29*(1+lam)*F t) ∧
      (∀ t ∈ Icc 1 T, 0 < V t ∧ |V t/Z t-1| ≤ neighborStabilityConstant*e*Θ^29 ∧
        |U t/V t+Z₁ t/Z t| ≤ 10*(neighborStabilityConstant*e*Θ^29)) := by
  intro e U V
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hΘ0 : 0 ≤ Θ := by linarith
  have hK : 1 ≤ neighborStabilityConstant := le_trans (by norm_num) neighborStabilityConstant_ge
  have hbase : 1000000*e*Θ^40 ≤ 1 := by
    have hnonneg := mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg he (pow_nonneg hΘ0 40))
    change 1000000*neighborStabilityConstant*e*Θ^40 ≤ 1 at hsmall
    nlinarith only [hsmall, hnonneg]
  have hpow : e*Θ^5 ≤ e*Θ^40 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 5 ≤ 40)) he
  obtain ⟨hεe, hRmc, hAmc, hCmc, hP, hQ, hN, hU, hV, hRclose, hAclose, hCclose, hnear⟩ :=
    physical_scaled_system hσ hσsmall hT0 hT ha hε hΘ hG hd hs₀
      (by change 1600*e*Θ^5 ≤ 1; nlinarith only [hbase, hpow, mul_nonneg he (pow_nonneg hΘ0 5)])
      hmap hMc hBd hmd hvd hrd hwd hm0 hv0 hmv hrw0 hB hB₁ hE hparent hb0 hk0 hh0 hrInitial
  exact ⟨hnear, controlled_neighbor_stage_references_within hσ hσsmall hΘ hT0 hT hε.le hεe
    hlam hsmall hRmc hAmc hCmc hP hQ hN hU hV hRclose hAclose hCclose hrInitial hvelocityInitial⟩

end Euler.PacketMovingFrame
