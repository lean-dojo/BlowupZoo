/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Amplification.Stability.Relative
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Euler.Amplification.Growth.Existence
import Euler.Original.Amplification.Stability.Neighbor.Controlled
import Euler.Original.Amplification.Stability.Propagator
import Euler.Original.Amplification.Frame.NormBounds
public import Euler.Original.Amplification.Frame

/-!
# Polynomial propagation of physical tangent vectors

Claim 4 of Proposition 4.1 needs the propagator of the tangent velocity equation (4.15) to grow no
faster than the primary scalar profile, up to a polynomial factor in `Θ`. The proof has
three steps. `scalarODE_slope_ratio_dominates` shows that solutions of the scalar equation (4.21)
with nonnegative initial slope grow at least as fast as the zero-slope solution.
`controlled_velocity_propagator_within` bounds the scaled two-state system relative to that
profile, and `scaled_pair_le_physical_norm` with `physical_velocity_le_scaled_state` converts
between physical tangent vectors and the scaled pair `(U,V)` of (4.16). The last section derives
`physical_tangent_propagator` from the physical ODEs and the parent decomposition, with the loss
`560Θ¹⁰/ε`.

## Main results

* `scalarODE_slope_ratio_dominates`: nonnegative initial slope dominates zero slope.
* `controlled_velocity_propagator_within`: the scaled pair `(U, V)` grows at most like `Z`, with
  loss `40Θ⁸`.
* `physical_tangent_propagator`: `‖w(t)‖ ≤ (560Θ¹⁰/ε)(Z(t)/Z(s))‖w(s)‖`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.3 and Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

section

/-! Relative growth of the primary scalar reference dominates zero slope. -/

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketGrowth

/-- Let `F` and `Z` solve the scalar equation (4.21) with `F(0) = Z(0) = 1`, `F′(0) = 0` and
`Z′(0) = λ ≥ 0`. For `0 ≤ s ≤ t`, the growth ratio `F(t)/F(s)` is at most `Z(t)/Z(s)`. -/
private theorem scalarODE_slope_ratio_dominates
    {σ lam s t : ℝ} {F F₁ Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hlam : 0 ≤ lam)
    (hF : ∀ x, 0 ≤ x → HasDerivAt F (F₁ x) x)
    (hZ : ∀ x, 0 ≤ x → HasDerivAt Z (Z₁ x) x)
    (hfluxF : ∀ x, 0 ≤ x → HasDerivAt (fun u ↦ (1 + (σ ^ 2 * u ^ 2) ^ 2) * F₁ u)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * x ^ 2)) * F x) x)
    (hfluxZ : ∀ x, 0 ≤ x → HasDerivAt (fun u ↦ (1 + (σ ^ 2 * u ^ 2) ^ 2) * Z₁ u)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * x ^ 2)) * Z x) x)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    F t/F s ≤ Z t/Z s := by
  have hFp := scalarODE_global_positive hσ hσsmall hF hfluxF hF0 (by rw [hF₁0])
  have hZp := scalarODE_global_positive hσ hσsmall hZ hfluxZ hZ0 (by rw [hZ₁0]; exact hlam)
  have ht : 0 ≤ t := hs.trans hst
  let D : ℝ → ℝ := fun x ↦ 1+(σ^2*x^2)^2
  have hquotient : ∀ x ∈ Icc 0 t,
      HasDerivAt (fun u ↦ Z u/F u) (lam/(D x*(F x)^2)) x := by
    have hh := quotient_derivative_of_flux
      (D := D) (c := fun x ↦ 2*(1-σ^2*(σ^2*x^2)))
      (fun x (hx : x ∈ Icc 0 t) ↦ hF x hx.1)
      (fun x hx ↦ hZ x hx.1) (fun x hx ↦ hfluxF x hx.1) (fun x hx ↦ hfluxZ x hx.1)
      (fun _ _ ↦ by dsimp [D]; positivity)
      (fun x hx ↦ ne_of_gt (hFp x hx.1))
    intro x hx
    simpa only [hF0, hF₁0, hZ₁0, D, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
      add_zero, one_mul, sub_zero] using hh x hx
  have hmono : MonotoneOn (fun x ↦ Z x/F x) (Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) t)
      (fun x hx ↦ (hquotient x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hquotient x (interior_subset hx)).hasDerivWithinAt)
    intro x _
    exact div_nonneg hlam (by dsimp [D]; positivity)
  have hr := hmono ⟨hs, hst⟩ ⟨ht, le_rfl⟩ hst
  have hp := (div_le_div_iff₀ (hFp s hs) (hFp t ht)).mp hr
  apply (div_le_div_iff₀ (hFp s hs) (hZp s hs)).mpr
  nlinarith only [hp]

end Euler.PacketMovingFrame

end

end

section

/-! The controlled velocity system has polynomial relative propagation. -/

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketRay Euler.PacketBridge Euler.PacketExistence

/-- For the scaled two-state system with coefficients within `4e`, `3e` and `5e` of the ideal
ones and the smallness `8·10⁶ eΘ²¹ ≤ 1`, the pair `(U, V)` grows at most like a solution `Z` of
(4.21) with any nonnegative initial slope:
`|U t|+|V t| ≤ 40Θ⁸(Z(t)/Z(s))(|U s|+|V s|)` for `0 ≤ s ≤ t ≤ T`. No restriction is imposed on
the initial velocity. -/
private theorem controlled_velocity_propagator_within
    {σ Θ T e ε : ℝ} {Z Z₁ U V P Q N : ℝ → ℝ}
    {R A C : ℝ → Fin 3 → Fin 3 → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 < T) (hT : T ≤ Θ) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hsmall : 8000000 * e * Θ ^ 21 ≤ 1)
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
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      |U t|+|V t| ≤ 40*Θ^8*(Z t/Z s)*(|U s|+|V s|) := by
  have he : 0 ≤ e := by linarith
  have hσ2 : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  obtain ⟨F, F₁, G, G₁, hF0, hF₁0, _, hG₁0, hF, hG, hfluxF, hfluxG⟩ :=
    scalarODE_exists_fundamental_system (sq_nonneg σ) hσ2
  have hΘ0 : 0 ≤ Θ := by linarith only [hΘ]
  have hgeom : 10000*e*Θ^5 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 5 ≤ 21)) he
    nlinarith only [hsmall, hh, mul_nonneg he (pow_nonneg hΘ0 21)]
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
  have hprop := velocity_propagator_bound_within hσ hσsmall hΘ hT0 hT
    (show 0 ≤ 200000*e by positivity) hs (fun t _ ↦ hF t) (fun t _ ↦ hG t)
    (fun t _ ↦ hfluxF t) (fun t _ ↦ hfluxG t) hF0 hF₁0 hG₁0 hU hV hU₁c hV₁c
    (fun t ht ↦ (hcontrol t ht).2 (U t) (V t))
  intro s t hstart hst ht
  have hratio := scalarODE_slope_ratio_dominates hσ hσsmall hZ₁0
    (fun x _ ↦ hF x) hZ (fun x _ ↦ hfluxF x) hfluxZ hF0 hF₁0 hZ0 rfl hstart hst
  have hcompare := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio (show 0 ≤ 40*Θ^8 by positivity))
    (add_nonneg (abs_nonneg (U s)) (abs_nonneg (V s)))
  exact (hprop s t hstart hst ht).trans hcompare

end Euler.PacketMovingFrame

end

end

section

/-! Polynomial conversion between physical tangent vectors and the two-state system. -/

noncomputable section


namespace Euler.PacketMovingFrame

open Euler.PacketNormalizedPrimary Euler.PacketRay InnerProductSpace

/-- The scaled velocity components `U` and `V` of (4.16) are bounded by `(2/ε)‖w‖`. -/
private theorem scaled_pair_le_physical_norm (m v w : ℝ → ℝ^3) {t₀ a ε τ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0) :
    |scaledVelocity m v w t₀ a ε τ 0|+|scaledVelocity m v w t₀ a ε τ 1| ≤
      (2/ε)*‖w (physicalTime t₀ a ε τ)‖ := by
  have hU := frame_coordinate_abs_le_norm (unit (m (physicalTime t₀ a ε τ)))
    (unit (v (physicalTime t₀ a ε τ))) (w (physicalTime t₀ a ε τ))
    (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv) 0
  have hV := frame_coordinate_abs_le_norm (unit (m (physicalTime t₀ a ε τ)))
    (unit (v (physicalTime t₀ a ε τ))) (w (physicalTime t₀ a ε τ))
    (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv) 1
  change |movingVelocity m v w (physicalTime t₀ a ε τ) 0| ≤ _ at hU
  change |movingVelocity m v w (physicalTime t₀ a ε τ) 1| ≤ _ at hV
  rw [← scaledVelocity_restore m v w (ne_of_gt hε) 0] at hU
  rw [← scaledVelocity_restore m v w (ne_of_gt hε) 1] at hV
  norm_num [velocityScale, Fin.ext_iff, abs_mul, abs_of_pos hε] at hU hV
  have hεV := mul_le_mul_of_nonneg_left hV hε.le
  have hεnorm := mul_le_mul_of_nonneg_right hε1 (norm_nonneg (w (physicalTime t₀ a ε τ)))
  have hh : |scaledVelocity m v w t₀ a ε τ 0|+|scaledVelocity m v w t₀ a ε τ 1| ≤
      (2*‖w (physicalTime t₀ a ε τ)‖)/ε := by
    apply (le_div_iff₀ hε).mpr
    nlinarith only [hU, hεV, hεnorm]
  convert! hh using 1
  ring

/-- When the scaled ray lies within `ρ ≤ 1/2` of a point `(P₀, Q₀, 1)` with `|P₀| ≤ Θ²` and
`|Q₀| ≤ 2Θ²`, the physical tangent vector satisfies `‖w‖ ≤ 7Θ²(|U|+|V|)`. -/
private theorem physical_velocity_le_scaled_state (m v r w : ℝ → ℝ^3)
    {s₀ t₀ a ε τ Θ ρ P₀ Q₀ : ℝ}
    (hs₀ : s₀ ≠ 0) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ⟪r (physicalTime t₀ a ε τ), w (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hΘ : 1 ≤ Θ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (hP₀ : |P₀| ≤ Θ ^ 2) (hQ₀ : |Q₀| ≤ 2 * Θ ^ 2)
    (hP : |scaledRay m v r s₀ t₀ a ε τ 0 - P₀| ≤ ρ)
    (hQ : |scaledRay m v r s₀ t₀ a ε τ 1 - Q₀| ≤ ρ)
    (hN : |scaledRay m v r s₀ t₀ a ε τ 2 - 1| ≤ ρ) :
    ‖w (physicalTime t₀ a ε τ)‖ ≤
      7*Θ^2*(|scaledVelocity m v w t₀ a ε τ 0|+|scaledVelocity m v w t₀ a ε τ 1|) := by
  let R := scaledRay m v r s₀ t₀ a ε τ
  let V := scaledVelocity m v w t₀ a ε τ
  have hpair := scaled_pairing_zero m v r w hs₀ (ne_of_gt hε) hm hv hmv hrw
  obtain ⟨hn, _, _, _, hw, _, _⟩ := geometric_bounds (ε := ε) (U := V 0) (V := V 1)
    hΘ hρ0 hρ hP₀ hQ₀ hP hQ hN
  have hNne : R 2 ≠ 0 := by linarith only [hn]
  have hthird := thirdVelocity_of_pairing R V hNne hpair
  rw [← hthird] at hw
  have hΘ2 : 1 ≤ Θ^2 := one_le_pow₀ hΘ
  have hV : norm3 (V 0) (V 1) (V 2) ≤ 7*Θ^2*(|V 0|+|V 1|) := by
    dsimp [norm3]
    have ht := mul_le_mul_of_nonneg_right hΘ2 (add_nonneg (abs_nonneg (V 0)) (abs_nonneg (V 1)))
    nlinarith only [hw, ht]
  exact (scaledVelocity_norm_le_norm3 m v w hε hε1 hm hv hmv).trans hV

end Euler.PacketMovingFrame

end

end

section

/-!
The propagator of an arbitrary physical tangent vector has polynomial loss relative to the
primary scalar profile. All scaled coefficients and tangency properties are derived from the
physical ODEs and the parent decomposition.
-/

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketNormalizedPrimary Euler.PacketRay InnerProductSpace ContinuousLinearMap

/-- The tangent velocity propagator of a physical primary grows at most like the scalar profile:
`‖w(t)‖ ≤ (560Θ¹⁰/ε)(Z(t)/Z(s))‖w(s)‖` for `0 ≤ s ≤ t ≤ T`, where `Z` solves (4.21) with
nonnegative initial slope. The scaled ray, coefficient and tangency bounds are derived from the
physical ODEs, the parent decomposition and the smallness `8·10⁶ eΘ²¹ ≤ 1`. -/
theorem physical_tangent_propagator
    {B B₁ M E : ℝ → ℝ^3 →L[ℝ] ℝ^3} {m v r w : ℝ → ℝ^3}
    {c s₀ t₀ a ε σ Θ T G d : ℝ} {S : Set ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hT0 : 0 < T) (hT : T ≤ Θ)
    (ha : 1 / 2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hs₀ : s₀ ≠ 0)
    (hsmall : 8000000 * (16 * (ε * Θ * (4 * G) ^ 2 + d)) * Θ ^ 21 ≤ 1)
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
    {Z Z₁ : ℝ → ℝ}
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    ContinuousOn Z (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 < Z t) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        ‖w (physicalTime t₀ a ε t)‖ ≤
          (560*Θ^10/ε)*(Z t/Z s)*‖w (physicalTime t₀ a ε s)‖ := by
  let e := 16*(ε*Θ*(4*G)^2+d)
  let Rp := scaledRay m v r s₀ t₀ a ε
  let Vp := scaledVelocity m v w t₀ a ε
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hΘ0 : 0 ≤ Θ := by linarith
  change 8000000*e*Θ^21 ≤ 1 at hsmall
  have heΘ : e ≤ e*Θ^21 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hΘ : 1 ≤ Θ^21) he
  have heSmall : e ≤ 1 := by nlinarith only [hsmall, heΘ, he]
  have hpow : e*Θ^5 ≤ e*Θ^21 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 5 ≤ 21)) he
  have hσsq : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  have hmapT : MapsTo (physicalTime t₀ a ε) (Icc 0 T) S :=
    fun _ ht ↦ hmap ⟨ht.1, ht.2.trans hT⟩
  obtain ⟨hεe, hRmc, hAmc, hCmc, hP, hQ, hN, hU, hV, hRclose, hAclose, hCclose, hnear⟩ :=
    physical_scaled_system hσ hσsmall hT0 hT ha hε hΘ hG hd hs₀
      (by change 1600*e*Θ^5 ≤ 1; nlinarith only [hsmall, hpow, mul_nonneg he (pow_nonneg hΘ0 5)])
      hmap hMc hBd hmd hvd hrd hwd hm0 hv0 hmv hrw0 hB hB₁ hE hparent hb0 hk0 hh0 hrInitial
  have hprop := controlled_velocity_propagator_within hσ hσsmall hΘ hT0 hT hε.le hεe hsmall
    hRmc hAmc hCmc hP hQ hN hU hV hRclose hAclose hCclose hrInitial hZ hfluxZ hZ0 hZ₁0
  have hZpos := Euler.PacketGrowth.scalarODE_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  refine ⟨(fun τ hτ ↦ (hZ τ hτ.1).continuousAt.continuousWithinAt),
    (fun τ hτ ↦ hZpos τ hτ.1), ?_⟩
  intro s t hs hst ht
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have htimeS := hmapT hsT
  have htimeT := hmapT htT
  have hε1 : ε ≤ 1 := hεe.trans heSmall
  have hρ0 : 0 ≤ 800*e*Θ^5 := by positivity
  have hρ : 800*e*Θ^5 ≤ 1/2 := by linarith
  have hrt : norm3 (Rp t 0-σ^2*t^2) (Rp t 1+2*σ^2*t) (Rp t 2-1) ≤ 800*e*Θ^5 :=
    (hnear t htT).1
  have hPt : |Rp t 0-σ^2*t^2| ≤ 800*e*Θ^5 := by
    dsimp [norm3] at hrt
    linarith only [hrt, abs_nonneg (Rp t 1+2*σ^2*t), abs_nonneg (Rp t 2-1)]
  have hQt : |Rp t 1-(-2*σ^2*t)| ≤ 800*e*Θ^5 := by
    rw [show Rp t 1-(-2*σ^2*t) = Rp t 1+2*σ^2*t by ring]
    dsimp [norm3] at hrt
    linarith only [hrt, abs_nonneg (Rp t 0-σ^2*t^2), abs_nonneg (Rp t 2-1)]
  have hNt : |Rp t 2-1| ≤ 800*e*Θ^5 := by
    dsimp [norm3] at hrt
    linarith only [hrt, abs_nonneg (Rp t 0-σ^2*t^2), abs_nonneg (Rp t 1+2*σ^2*t)]
  have htΘ : t ≤ Θ := ht.trans hT
  obtain ⟨hP₀, hQ₀⟩ := ideal_ray_bounds (sq_nonneg σ) hσsq htT.1 htΘ hΘ
  have hfinish := physical_velocity_le_scaled_state m v r w hs₀ hε hε1
    (hm0 _ htimeT) (hv0 _ htimeT) (hmv _ htimeT) (hnear t htT).2.2 hΘ hρ0 hρ hP₀ hQ₀ hPt hQt hNt
  have hstart :=
      scaled_pair_le_physical_norm m v w hε hε1 (hm0 _ htimeS) (hv0 _ htimeS) (hmv _ htimeS)
  have hratio : 0 ≤ Z t/Z s := div_nonneg (hZpos t htT.1).le (hZpos s hs).le
  have h1 := mul_le_mul_of_nonneg_left (hprop s t hs hst ht) (show 0 ≤ 7*Θ^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hstart (show 0 ≤ 280*Θ^10*(Z t/Z s) by positivity)
  calc
    _ ≤ 7*Θ^2*(|Vp t 0|+|Vp t 1|) := hfinish
    _ ≤ 7*Θ^2*(40*Θ^8*(Z t/Z s)*(|Vp s 0|+|Vp s 1|)) := h1
    _ = 280*Θ^10*(Z t/Z s)*(|Vp s 0|+|Vp s 1|) := by ring
    _ ≤ 280*Θ^10*(Z t/Z s)*((2/ε)*‖w (physicalTime t₀ a ε s)‖) := h2
    _ = _ := by ring

end Euler.PacketMovingFrame

end

end
