/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Amplification.Stability.Consequences

import Euler.Amplification.Growth.Existence
public import Euler.Original.Amplification.Stability.Neighbor.Stability
import Euler.Original.Amplification.Stability.WithinRay

/-!
# Controlled neighbor solutions

Neighboring labels start with a small initial discrepancy from the center. The normalized
physical equations keep this discrepancy, and the stability argument of §4.5 controls it
relative to the growing central solution. The scalar comparison solutions are constructed, and
the third ray coordinate and all denominator bounds follow from the ray equation (4.2).

## Main definitions

* `Euler.PacketMovingFrame.neighborStabilityConstant`: the constant `K` of the neighbor estimate.

## Main results

* `Euler.PacketMovingFrame.ray_controlled_velocity_error_within`: the ray of a neighbor stays
  within `800 e Θ⁵` of the ideal ray, its third coordinate stays above `1/2`, and the velocity
  error is controlled by the ray error.
* `Euler.PacketMovingFrame.controlled_neighbor_relative_error_within`: the velocity of a neighbor
  stays close to a comparison solution `Z`, relative to the central solution `F`.
* `Euler.PacketMovingFrame.controlled_neighbor_stage_references_within`: the comparison solutions
  exist, and after time one the neighbor velocity has relative error at most
  `neighborStabilityConstant * e * Θ ^ 29`.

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

open Set Real Euler.PacketRay Euler.PacketBridge Euler.PacketGrowth Euler.PacketFrameStability
  Euler.PacketExistence

/-- The velocity error of a neighbor is controlled by the ray error, within the interval. -/
theorem ray_controlled_velocity_error_within
    {β Θ T e ε : ℝ} {R A C : ℝ → Fin 3 → Fin 3 → ℝ} {P Q N : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβupper : β ≤ 1) (hΘ : 1 ≤ Θ) (hT0 : 0 < T) (hT : T ≤ Θ)
    (hε : 0 ≤ ε) (hεe : ε ≤ e) (hsmall : 10000 * e * Θ ^ 5 ≤ 1)
    (hRc : ∀ i j, ContinuousOn (fun t ↦ R t i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P
      (R t 0 0 * P t + R t 0 1 * Q t + R t 0 2 * N t) (Icc 0 T) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q
      (R t 1 0 * P t + R t 1 1 * Q t + R t 1 2 * N t) (Icc 0 T) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivWithinAt N
      (R t 2 0 * P t + R t 2 1 * Q t + R t 2 2 * N t) (Icc 0 T) t)
    (hRclose : ∀ t ∈ Icc 0 T, ∀ i j, |R t i j - idealRayEntry β i j| ≤ 4 * e)
    (hAclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j - idealVelocityEntry β i j| ≤ 3 * e)
    (hCclose : ∀ t ∈ Icc 0 T, ∀ j,
      |C t 0 j - idealUnprojectedEntry 0 j| ≤ 5 * e ∧
      |C t 1 j - idealUnprojectedEntry 1 j| ≤ 5 * e)
    (hinitial : norm3 (P 0) (Q 0) (N 0 - 1) ≤ e) :
    ∀ t ∈ Icc 0 T,
      (norm3 (P t-β*t^2) (Q t+2*β*t) (N t-1) ≤ 800*e*Θ^5 ∧ 1/2 ≤ N t) ∧
      ∀ U V : ℝ,
        |velocityFirstRhs (A t) (C t) ε (P t) (Q t) (N t) U V-idealVelocityFirst β t U V|+
          |velocitySecondRhs (A t) (C t) ε (P t) (Q t) (N t) U V+U| ≤
            200000*e*Θ^12*(|U|+|V|) := by
  have he : 0 ≤ e := by linarith
  have hΘ0 : 0 ≤ Θ := by linarith only [hΘ]
  have hs : 400*(4*e)*Θ^5 ≤ 1 := by nlinarith only [hsmall, mul_nonneg he (pow_nonneg hΘ0 5)]
  have hi : norm3 (P 0) (Q 0) (N 0-1) ≤ 4*e := hinitial.trans (by linarith only [he])
  have hnear := ray_closeness_within hβ hβupper hΘ hT0 hT
    (show 0 ≤ 4*e by positivity) hs hRc hP hQ hN hRclose hi
  intro t ht
  obtain ⟨herr, hn⟩ := hnear t ht
  have herr' : norm3 (P t-β*t^2) (Q t+2*β*t) (N t-1) ≤ 800*e*Θ^5 := by linarith
  refine ⟨⟨herr', hn⟩, fun U V ↦ ?_⟩
  unfold norm3 at herr'
  have herrorP : |P t-β*t^2| ≤ 800*e*Θ^5 := by
    linarith only [herr', abs_nonneg (Q t+2*β*t), abs_nonneg (N t-1)]
  have herrorQ : |Q t-(-2*β*t)| ≤ 800*e*Θ^5 := by
    rw [show Q t-(-2*β*t) = Q t+2*β*t by ring]
    linarith only [herr', abs_nonneg (P t-β*t^2), abs_nonneg (N t-1)]
  have herrorN : |N t-1| ≤ 800*e*Θ^5 := by
    linarith only [herr', abs_nonneg (P t-β*t^2), abs_nonneg (Q t+2*β*t)]
  have htΘ : t ≤ Θ := ht.2.trans hT
  obtain ⟨hP₀, hQ₀⟩ := ideal_ray_bounds hβ hβupper ht.1 htΘ hΘ
  have hb : |β| ≤ 1 := by rwa [abs_of_nonneg hβ]
  exact velocity_rhs_error_firstTwo hΘ hε hεe hsmall hb (hAclose t ht)
    (hCclose t ht) hP₀ hQ₀ herrorP herrorQ herrorN

/-- The relative error of a neighbor with respect to the center, within the interval. -/
theorem controlled_neighbor_relative_error_within
    {σ Θ T e ε lam : ℝ} {F F₁ G G₁ Z Z₁ U V P Q N : ℝ → ℝ}
    {R A C : ℝ → Fin 3 → Fin 3 → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 < T) (hT : T ≤ Θ) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hlam : 0 ≤ lam) (hsmall : 8000000 * e * Θ ^ 21 ≤ 1)
    (hF : ∀ t, 0 ≤ t → HasDerivAt F (F₁ t) t)
    (hG : ∀ t, 0 ≤ t → HasDerivAt G (G₁ t) t)
    (hfluxF : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * F₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * F t) t)
    (hfluxG : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * G₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * G t) t)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hG₁0 : G₁ 0 = 1)
    (hRc : ∀ i j, ContinuousOn (fun t ↦ R t i j) (Icc 0 T))
    (hAc : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc 0 T))
    (hCc : ∀ i j, ContinuousOn (fun t ↦ C t i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P
      (R t 0 0 * P t + R t 0 1 * Q t + R t 0 2 * N t) (Icc 0 T) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q
      (R t 1 0 * P t + R t 1 1 * Q t + R t 1 2 * N t) (Icc 0 T) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivWithinAt N
      (R t 2 0 * P t + R t 2 1 * Q t + R t 2 2 * N t) (Icc 0 T) t)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U
      (velocityFirstRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V
      (velocitySecondRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) (Icc 0 T) t)
    (hRclose : ∀ t ∈ Icc 0 T, ∀ i j, |R t i j - idealRayEntry (σ ^ 2) i j| ≤ 4 * e)
    (hAclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j - idealVelocityEntry (σ ^ 2) i j| ≤ 3 * e)
    (hCclose : ∀ t ∈ Icc 0 T, ∀ j,
      |C t 0 j - idealUnprojectedEntry 0 j| ≤ 5 * e ∧
      |C t 1 j - idealUnprojectedEntry 1 j| ≤ 5 * e)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hrayInitial : norm3 (P 0) (Q 0) (N 0 - 1) ≤ e)
    (hvelocityInitial : |V 0 - 1| + |U 0 + lam| ≤ e)
    (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam) :
    ∀ t ∈ Icc 0 T,
      |V t-Z t|+|U t+Z₁ t| ≤ 400000000*e*Θ^29*(1+lam)*F t := by
  have he : 0 ≤ e := by linarith
  have hΘ0 : 0 ≤ Θ := by linarith only [hΘ]
  have hσ2 : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  have hgeom : 10000*e*Θ^5 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 5 ≤ 21)) he
    nlinarith only [hsmall, hh, mul_nonneg he (pow_nonneg hΘ0 21)]
  have he1 : e ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ hΘ : 1 ≤ Θ^21) he
    nlinarith only [hsmall, hh, he]
  have hcontrol := ray_controlled_velocity_error_within (sq_nonneg σ) hσ2 hΘ hT0 hT
    hε hεe hgeom hRc hP hQ hN hRclose hAclose hCclose hrayInitial
  have hPc : ContinuousOn P (Icc 0 T) := fun t ht ↦ (hP t ht).continuousWithinAt
  have hQc : ContinuousOn Q (Icc 0 T) := fun t ht ↦ (hQ t ht).continuousWithinAt
  have hNc : ContinuousOn N (Icc 0 T) := fun t ht ↦ (hN t ht).continuousWithinAt
  have hUc : ContinuousOn U (Icc 0 T) := fun t ht ↦ (hU t ht).continuousWithinAt
  have hVc : ContinuousOn V (Icc 0 T) := fun t ht ↦ (hV t ht).continuousWithinAt
  have hNne : ∀ t ∈ Icc 0 T, N t ≠ 0 := by grind
  obtain ⟨hU₁c, hV₁c⟩ := continuousOn_velocity_rhs (ε := ε) hAc hCc hPc hQc hNc hUc hVc hNne
  have hs : 40*(200000*e)*Θ^21 ≤ 1 := by nlinarith only [hsmall]
  have herror := velocity_difference_bound_within hσ hσsmall hΘ hT0 hT
    (show 0 ≤ 200000*e by positivity) hs hF hG hfluxF hfluxG hF0 hF₁0 hG₁0
    hU hV hU₁c hV₁c hZ hfluxZ (fun t ht ↦ (hcontrol t ht).2 (U t) (V t))
  have hcoef : 20*e*Θ^8+800*(200000*e)*Θ^29*(1+lam+e) ≤ 400000000*e*Θ^29*(1+lam) := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 8 ≤ 29))
      (show 0 ≤ 20*e by positivity)
    have h2 := mul_le_mul_of_nonneg_left (show 1+lam+e ≤ 2*(1+lam) by linarith only [he1, hlam])
      (show 0 ≤ 160000000*e*Θ^29 by positivity)
    nlinarith only [h1, h2, mul_nonneg (mul_nonneg he (pow_nonneg hΘ0 29)) hlam,
      mul_nonneg he (pow_nonneg hΘ0 29)]
  intro t ht
  have hFp : 0 ≤ F t := (scalarODE_global_positive hσ hσsmall hF hfluxF hF0
    (by rw [hF₁0]) t ht.1).le
  have hh := herror t ht
  rw [hZ0, hZ₁0] at hh
  exact (neighbor_initial_error_bound hΘ (show 0 ≤ 200000*e by positivity) hlam hFp
    hvelocityInitial hh).trans (mul_le_mul_of_nonneg_right hcoef hFp)

/-- The stability constant `K = 4·10⁸ / c₀ ≈ 6.4·10⁸` of the neighbor estimate. Here `4·10⁸` is
the state error coefficient of `controlled_neighbor_relative_error_within` and
`c₀ = 625739/10⁶` is the rational lower bound for the reduction integral
`∫₀¹ ds / ((1 + ε⁴ s⁴) U(s)²)` (`scalarODE_reduction_integral_one_lower_rational`), which turns
the state error into a relative error. -/
@[expose] def neighborStabilityConstant : ℝ := 400000000 * (1000000 / 625739)

/-- The stability constant is at least `6·10⁸`. -/
theorem neighborStabilityConstant_ge : 600000000 ≤ neighborStabilityConstant := by cas

/-- The stability constant is positive. -/
theorem neighborStabilityConstant_pos : 0 < neighborStabilityConstant :=
  lt_of_lt_of_le (by norm_num) neighborStabilityConstant_ge

/-- The neighbor estimate relative to the stage references, within the interval. -/
theorem controlled_neighbor_stage_references_within
    {σ Θ T e ε lam : ℝ} {U V P Q N : ℝ → ℝ} {R A C : ℝ → Fin 3 → Fin 3 → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 < T) (hT : T ≤ Θ) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hlam : 0 ≤ lam) (hsmall : 1000000 * neighborStabilityConstant * e * Θ ^ 40 ≤ 1)
    (hRc : ∀ i j, ContinuousOn (fun t ↦ R t i j) (Icc 0 T))
    (hAc : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc 0 T))
    (hCc : ∀ i j, ContinuousOn (fun t ↦ C t i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P
      (R t 0 0 * P t + R t 0 1 * Q t + R t 0 2 * N t) (Icc 0 T) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q
      (R t 1 0 * P t + R t 1 1 * Q t + R t 1 2 * N t) (Icc 0 T) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivWithinAt N
      (R t 2 0 * P t + R t 2 1 * Q t + R t 2 2 * N t) (Icc 0 T) t)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U
      (velocityFirstRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V
      (velocitySecondRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) (Icc 0 T) t)
    (hRclose : ∀ t ∈ Icc 0 T, ∀ i j, |R t i j - idealRayEntry (σ ^ 2) i j| ≤ 4 * e)
    (hAclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j - idealVelocityEntry (σ ^ 2) i j| ≤ 3 * e)
    (hCclose : ∀ t ∈ Icc 0 T, ∀ j,
      |C t 0 j - idealUnprojectedEntry 0 j| ≤ 5 * e ∧
      |C t 1 j - idealUnprojectedEntry 1 j| ≤ 5 * e)
    (hrayInitial : norm3 (P 0) (Q 0) (N 0 - 1) ≤ e)
    (hvelocityInitial : |V 0 - 1| + |U 0 + lam| ≤ e) :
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
  have he : 0 ≤ e := by linarith
  have hσ2 : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  obtain ⟨F, F₁, G, G₁, hF0, hF₁0, _, hG₁0, hF, hG, hfluxF, hfluxG⟩ :=
    scalarODE_exists_fundamental_system (sq_nonneg σ) hσ2
  obtain ⟨Z, Z₁, hZ0, hZ₁0, hZ, hfluxZ⟩ := scalarODE_exists_global (sq_nonneg σ) hσ2 1 lam
  have hK := neighborStabilityConstant_ge
  have hΘ0 : 0 ≤ Θ := by linarith only [hΘ]
  have hsmallODE : 8000000*e*Θ^21 ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 21 ≤ 40)) he
    have hprod := mul_nonneg (show 0 ≤ neighborStabilityConstant-8 by linarith only [hK])
      (mul_nonneg he (pow_nonneg hΘ0 40))
    nlinarith only [hsmall, hm, hprod]
  have herror := controlled_neighbor_relative_error_within hσ hσsmall hΘ hT0 hT hε hεe
    hlam hsmallODE (fun t _ ↦ hF t) (fun t _ ↦ hG t) (fun t _ ↦ hfluxF t) (fun t _ ↦ hfluxG t)
    hF0 hF₁0 hG₁0 hRc hAc hCc hP hQ hN hU hV hRclose hAclose hCclose
    (fun t _ ↦ hZ t) (fun t _ ↦ hfluxZ t) hrayInitial hvelocityInitial hZ0 hZ₁0
  refine ⟨F, F₁, Z, Z₁, hF0, hF₁0, hZ0, hZ₁0, hF, hZ, hfluxF, hfluxZ, herror, fun t ht ↦ ?_⟩
  let δ := 400000000*e*Θ^29
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hs : 2 * (1000000 / 625739) * δ ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 29 ≤ 40))
      (show 0 ≤ neighborStabilityConstant*e by positivity [neighborStabilityConstant])
    have hn : 0 ≤ neighborStabilityConstant*e*Θ^40 := by positivity [neighborStabilityConstant]
    dsimp [δ]
    unfold neighborStabilityConstant at hm hn hsmall
    nlinarith only [hm, hn, hsmall]
  have herror' : |V t-Z t|+|U t+Z₁ t| ≤ δ*(1+lam)*F t :=
    herror t ⟨by linarith only [ht.1], ht.2⟩
  have hc := scalarODE_relative_state_consequences hσ hσsmall hlam ht.1 hδ hs
    (fun t _ ↦ hF t) (fun t _ ↦ hZ t) (fun t _ ↦ hfluxF t) (fun t _ ↦ hfluxZ t)
    hF0 hF₁0 hZ0 hZ₁0 herror'
  dsimp only [δ] at hc
  unfold neighborStabilityConstant
  exact ⟨hc.1, by linarith only [hc.2.1], by linarith only [hc.2.2]⟩

end Euler.PacketMovingFrame
