/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Amplification.Growth.Existence
import Euler.Original.Amplification.Stability.Relative
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Euler.Original.Amplification.Stability.Neighbor.Physical
import Euler.Original.Amplification.NextFrame.Sizes.BeforeTargetSize

/-!
# Uniform amplification over a family of labels

The growth argument of §4.4 and §4.5 compares every packet label with one ideal solution of
the scalar equation (4.21), `((1+σ⁴τ⁴)Z')' = 2(1-σ⁴τ²)Z` with `σ² = β`.
`scalarODE_state_eq_of_initial` shows that this equation and its initial state determine the
solution, so neighboring labels can share one reference. `physical_family_amplification_and_size`
then gives, uniformly over a family of labels: the ray estimate (4.18), the velocity stability of
§4.5 relative to the shared reference, positivity of the transverse component for `τ ≥ 1`, and the
size comparison of Claim 3 of Proposition 4.1 with the central label at the target time.

## Main results

* `scalarODE_state_eq_of_initial`: uniqueness for the scalar equation (4.21) with its state.
* `physical_family_amplification_and_size`: the ray, velocity and size estimates, uniform over a
  family of labels.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.4 and 4.5; Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

section

/-! Uniqueness for the scalar comparison equation, including its state. -/

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketGrowth Euler.PacketExistence

/-- Uniqueness for the scalar equation (4.21): two solutions with the same value and flux at `τ = 0`
agree, together with their derivatives, for all `τ ≥ 0`. -/
private theorem scalarODE_state_eq_of_initial
    {σ : ℝ} {Z Z₁ W W₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hW : ∀ t, 0 ≤ t → HasDerivAt W (W₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hfluxW : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * W₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * W t) t)
    (hi : Z 0 = W 0) (hi₁ : Z₁ 0 = W₁ 0) :
    ∀ t, 0 ≤ t → Z t = W t ∧ Z₁ t = W₁ t := by
  have hσ2 : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  obtain ⟨F, F₁, hF0, hF₁0, hF, hfluxF⟩ := scalarODE_exists_global (sq_nonneg σ) hσ2 1 0
  intro t ht
  have hdiff : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun x ↦ Z x-W x) (Z₁ s-W₁ s) s := by
    intro s hs
    exact (hZ s hs.1).sub (hW s hs.1)
  have hfluxdiff : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun x ↦ (1+(σ^2*x^2)^2)*(Z₁ x-W₁ x))
        (2*(1-σ^2*(σ^2*s^2))*(Z s-W s)) s := by
    intro s hs
    convert! (hfluxZ s hs.1).sub (hfluxW s hs.1) using 1
    · ext x
      dsimp only [Pi.sub_apply]
      ring
    · ring
  have hb := scalarODE_relative_propagator hσ hσsmall (le_max_left 1 t)
    (by norm_num : (0:ℝ) ≤ 0) ht (le_max_right 1 t)
    (fun s _ ↦ hF s) (fun s _ ↦ hfluxF s) hF0 hF₁0 hdiff hfluxdiff
  simp only [hi, hi₁, sub_self, abs_zero, add_zero, mul_zero] at hb
  have hz : |Z t-W t| = 0 := by linarith only [hb, abs_nonneg (Z t-W t), abs_nonneg (Z₁ t-W₁ t)]
  have hz₁ : |Z₁ t-W₁ t| = 0 := by linarith only [hb, abs_nonneg (Z t-W t), abs_nonneg (Z₁ t-W₁ t)]
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hz), sub_eq_zero.mp (abs_eq_zero.mp hz₁)⟩

end Euler.PacketMovingFrame

end

end

section

/-!
Amplification and size control, uniform over the neighboring labels, from the physical
equations. By uniqueness all labels share one scalar reference.
-/

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketNormalizedPrimary Euler.PacketRay InnerProductSpace ContinuousLinearMap

/-- For every label `ξ` of a family, under the parent hypotheses of §4.1 and the smallness
`10⁶·C_nb·e·Θ⁴⁰ ≤ 1`: the scaled ray stays within `800 e Θ⁵` of the ideal ray with `N ≥ 1/2`,
the scaled velocity follows one common solution `Z` of (4.21) with relative error
`C_nb·e·Θ²⁹` for `τ ≥ 1`, and the size `|m||v|` is at most `64` times the central size at `T`. -/
theorem physical_family_amplification_and_size {α : Type*} (center : α)
    {B B₁ : ℝ → ℝ^3 →L[ℝ] ℝ^3} {M E : α → ℝ → ℝ^3 →L[ℝ] ℝ^3}
    {m v : ℝ → ℝ^3} {r w : α → ℝ → ℝ^3}
    {c s₀ t₀ a ε σ Θ T G d lam : ℝ} {S : Set ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hT0 : 1 ≤ T) (hT : T ≤ Θ)
    (ha : 1 / 2 ≤ a) (hε : 0 < ε) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hs₀ : 0 < s₀) (hlam : 0 ≤ lam)
    (hsmall : 1000000 * neighborStabilityConstant * (16 * (ε * Θ * (4 * G) ^ 2 + d)) * Θ ^ 40 ≤ 1)
    (hmap : MapsTo (physicalTime t₀ a ε) (Icc 0 Θ) S)
    (hMc : ∀ ξ, ContinuousOn (M ξ) S)
    (hBd : ∀ t ∈ S, HasDerivWithinAt B (B₁ t) S t)
    (hmd : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hvd : ∀ t ∈ S, HasDerivWithinAt v (-(B t) (v t) +
      (2 * ⟪m t, (B t) (v t)⟫_ℝ / ‖m t‖ ^ 2) • m t) S t)
    (hrd : ∀ ξ t, t ∈ S → HasDerivWithinAt (r ξ) (-(M ξ t).adjoint (r ξ t)) S t)
    (hwd : ∀ ξ t, t ∈ S → HasDerivWithinAt (w ξ) (-(M ξ t) (w ξ t) +
      (2 * ⟪r ξ t, (M ξ t) (w ξ t)⟫_ℝ / ‖r ξ t‖ ^ 2) • r ξ t) S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t, v t⟫_ℝ = 0) (hrw0 : ∀ ξ, ⟪r ξ t₀, w ξ t₀⟫_ℝ = 0)
    (hB : ∀ t ∈ S, ‖B t‖ ≤ G) (hB₁ : ∀ t ∈ S, ‖B₁ t‖ ≤ G ^ 2)
    (hE : ∀ ξ t, t ∈ S → ‖E ξ t‖ ≤ d)
    (hparent : ∀ ξ t, t ∈ S → M ξ t = B t +
      primaryShear c m v t • rankOne ℝ (unit (v t)) (unit (m t)) + E ξ t)
    (hb0 : rescaledFrame B m v t₀ a ε 0 0 1 = a)
    (hk0 : rescaledFrame B m v t₀ a ε 0 2 1 = a * σ ^ 2)
    (hh0 : rescaledShear c m v t₀ a ε 0 = a / ε ^ 2)
    (hrInitial : ∀ ξ,
      norm3 (scaledRay m v (r ξ) s₀ t₀ a ε 0 0) (scaledRay m v (r ξ) s₀ t₀ a ε 0 1)
        (scaledRay m v (r ξ) s₀ t₀ a ε 0 2 - 1) ≤ 16 * (ε * Θ * (4 * G) ^ 2 + d))
    (hvelocityInitial : ∀ ξ, |scaledVelocity m v (w ξ) t₀ a ε 0 1 - 1| +
      |scaledVelocity m v (w ξ) t₀ a ε 0 0 + lam| ≤ 16 * (ε * Θ * (4 * G) ^ 2 + d)) :
    let e := 16*(ε*Θ*(4*G)^2+d)
    ∃ F F₁ Z Z₁ : ℝ → ℝ,
      F 0 = 1 ∧ F₁ 0 = 0 ∧ Z 0 = 1 ∧ Z₁ 0 = lam ∧
      (∀ t, HasDerivAt F (F₁ t) t) ∧ (∀ t, HasDerivAt Z (Z₁ t) t) ∧
      (∀ t, HasDerivAt (fun s ↦ (1+(σ^2*s^2)^2)*F₁ s)
        (2*(1-σ^2*(σ^2*t^2))*F t) t) ∧
      (∀ t, HasDerivAt (fun s ↦ (1+(σ^2*s^2)^2)*Z₁ s)
        (2*(1-σ^2*(σ^2*t^2))*Z t) t) ∧
      (∀ ξ τ, τ ∈ Icc 0 T →
        norm3 (scaledRay m v (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2)
          (scaledRay m v (r ξ) s₀ t₀ a ε τ 1+2*σ^2*τ)
          (scaledRay m v (r ξ) s₀ t₀ a ε τ 2-1) ≤ 800*e*Θ^5 ∧
        1/2 ≤ scaledRay m v (r ξ) s₀ t₀ a ε τ 2 ∧
        ⟪r ξ (physicalTime t₀ a ε τ), w ξ (physicalTime t₀ a ε τ)⟫_ℝ = 0) ∧
      (∀ ξ τ, τ ∈ Icc 0 T →
        |scaledVelocity m v (w ξ) t₀ a ε τ 1-Z τ|+
          |scaledVelocity m v (w ξ) t₀ a ε τ 0+Z₁ τ| ≤ 400000000*e*Θ^29*(1+lam)*F τ) ∧
      (∀ ξ τ, τ ∈ Icc 1 T →
        0 < scaledVelocity m v (w ξ) t₀ a ε τ 1 ∧
        |scaledVelocity m v (w ξ) t₀ a ε τ 1/Z τ-1| ≤ neighborStabilityConstant*e*Θ^29 ∧
        |scaledVelocity m v (w ξ) t₀ a ε τ 0/scaledVelocity m v (w ξ) t₀ a ε τ 1+Z₁ τ/Z τ|
          ≤ 10*(neighborStabilityConstant*e*Θ^29)) ∧
      (∀ ξ τ, τ ∈ Icc 1 T →
        ‖r ξ (physicalTime t₀ a ε τ)‖*‖w ξ (physicalTime t₀ a ε τ)‖ ≤
          64*(‖r center (physicalTime t₀ a ε T)‖*‖w center (physicalTime t₀ a ε T)‖)) := by
  have hΘ : 1 ≤ Θ := by linarith
  let e := 16*(ε*Θ*(4*G)^2+d)
  have hTpos : 0 < T := by linarith only [hT0]
  have hall (ξ : α) := physical_neighbor_stage_references hσ hσsmall hTpos hT ha hε hΘ hG hd
    (ne_of_gt hs₀) hlam hsmall hmap (hMc ξ) hBd hmd hvd (hrd ξ) (hwd ξ) hm0 hv0 hmv (hrw0 ξ)
    hB hB₁ (hE ξ) (hparent ξ) hb0 hk0 hh0 (hrInitial ξ) (hvelocityInitial ξ)
  obtain ⟨_, F, F₁, Z, Z₁, hF0, hF₁0, hZ0, hZ₁0, hF, hZ, hfluxF, hfluxZ, _, _⟩ := hall center
  have hcommon (ξ : α) :
      (∀ τ ∈ Icc 0 T,
        norm3 (scaledRay m v (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2)
          (scaledRay m v (r ξ) s₀ t₀ a ε τ 1+2*σ^2*τ)
          (scaledRay m v (r ξ) s₀ t₀ a ε τ 2-1) ≤ 800*e*Θ^5 ∧
        1/2 ≤ scaledRay m v (r ξ) s₀ t₀ a ε τ 2 ∧
        ⟪r ξ (physicalTime t₀ a ε τ), w ξ (physicalTime t₀ a ε τ)⟫_ℝ = 0) ∧
      (∀ τ ∈ Icc 0 T,
        |scaledVelocity m v (w ξ) t₀ a ε τ 1-Z τ|+
          |scaledVelocity m v (w ξ) t₀ a ε τ 0+Z₁ τ| ≤ 400000000*e*Θ^29*(1+lam)*F τ) ∧
      (∀ τ ∈ Icc 1 T,
        0 < scaledVelocity m v (w ξ) t₀ a ε τ 1 ∧
        |scaledVelocity m v (w ξ) t₀ a ε τ 1/Z τ-1| ≤ neighborStabilityConstant*e*Θ^29 ∧
        |scaledVelocity m v (w ξ) t₀ a ε τ 0/scaledVelocity m v (w ξ) t₀ a ε τ 1+Z₁ τ/Z τ|
          ≤ 10*(neighborStabilityConstant*e*Θ^29)) := by
    obtain ⟨hray, F', F₁', Z', Z₁', hF0', hF₁0', hZ0', hZ₁0', hF', hZ', hfluxF', hfluxZ', herr,
        hrel⟩ := hall ξ
    have hFeq := scalarODE_state_eq_of_initial hσ hσsmall (fun t _ ↦ hF' t) (fun t _ ↦ hF t)
      (fun t _ ↦ hfluxF' t) (fun t _ ↦ hfluxF t) (hF0'.trans hF0.symm) (hF₁0'.trans hF₁0.symm)
    have hZeq := scalarODE_state_eq_of_initial hσ hσsmall (fun t _ ↦ hZ' t) (fun t _ ↦ hZ t)
      (fun t _ ↦ hfluxZ' t) (fun t _ ↦ hfluxZ t) (hZ0'.trans hZ0.symm) (hZ₁0'.trans hZ₁0.symm)
    refine ⟨hray, ?_, ?_⟩
    · intro τ hτ
      simpa only [(hFeq τ hτ.1).1, (hZeq τ hτ.1).1, (hZeq τ hτ.1).2] using herr τ hτ
    · intro τ hτ
      have ht0 : 0 ≤ τ := by linarith only [hτ.1]
      simpa only [(hZeq τ ht0).1, (hZeq τ ht0).2] using hrel τ hτ
  refine ⟨F, F₁, Z, Z₁, hF0, hF₁0, hZ0, hZ₁0, hF, hZ, hfluxF, hfluxZ,
    (fun ξ ↦ (hcommon ξ).1), (fun ξ ↦ (hcommon ξ).2.1), (fun ξ ↦ (hcommon ξ).2.2), ?_⟩
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hεe : ε ≤ e := by
    have hg : 1 ≤ (4*G)^2 := by nlinarith only [hG, sq_nonneg (G-1)]
    have hc : 1 ≤ Θ*(4*G)^2 := by
      simpa only [one_mul] using mul_le_mul hΘ hg
        (by norm_num : (0:ℝ) ≤ 1) (by linarith only [hΘ] : 0 ≤ Θ)
    have hh := mul_le_mul_of_nonneg_left hc hε.le
    dsimp [e]
    nlinarith only [hh, hd, hε]
  have hK : 1 ≤ neighborStabilityConstant :=
      (by norm_num : (1:ℝ) ≤ 600000000).trans neighborStabilityConstant_ge
  have hsub : Icc (1:ℝ) T ⊆ Icc 0 T := fun _ ht ↦ ⟨by linarith only [ht.1], ht.2⟩
  have htime {τ : ℝ} (hτ : τ ∈ Icc 1 T) : physicalTime t₀ a ε τ ∈ S :=
    hmap ⟨(hsub hτ).1, hτ.2.trans hT⟩
  have hrays (ξ : α) (τ : ℝ) (hτ : τ ∈ Icc 1 T) :
      |scaledRay m v (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2| ≤ 800*e*Θ^5 ∧
      |scaledRay m v (r ξ) s₀ t₀ a ε τ 1-(-2*σ^2*τ)| ≤ 800*e*Θ^5 ∧
      |scaledRay m v (r ξ) s₀ t₀ a ε τ 2-1| ≤ 800*e*Θ^5 := by
    have hh := ((hcommon ξ).1 τ (hsub hτ)).1
    unfold norm3 at hh
    have hqeq : scaledRay m v (r ξ) s₀ t₀ a ε τ 1-(-2*σ^2*τ) =
        scaledRay m v (r ξ) s₀ t₀ a ε τ 1+2*σ^2*τ := by ring
    rw [hqeq]
    constructor
    · linarith only [hh, abs_nonneg (scaledRay m v (r ξ) s₀ t₀ a ε τ 1+2*σ^2*τ),
        abs_nonneg (scaledRay m v (r ξ) s₀ t₀ a ε τ 2-1)]
    constructor
    · linarith only [hh, abs_nonneg (scaledRay m v (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2),
        abs_nonneg (scaledRay m v (r ξ) s₀ t₀ a ε τ 2-1)]
    · linarith only [hh, abs_nonneg (scaledRay m v (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2),
        abs_nonneg (scaledRay m v (r ξ) s₀ t₀ a ε τ 1+2*σ^2*τ)]
  exact physical_before_target_size_bound center (fun _ ↦ m) (fun _ ↦ v) r w
    hs₀ hε hσ hσsmall hT0 hT hK hεe hsmall
    (fun _ _ hτ ↦ hm0 _ (htime hτ)) (fun _ _ hτ ↦ hv0 _ (htime hτ))
    (fun _ _ hτ ↦ hmv _ (htime hτ)) (fun ξ τ hτ ↦ ((hcommon ξ).1 τ (hsub hτ)).2.2)
    (fun t _ ↦ hZ t) (fun t _ ↦ hfluxZ t) hZ0 (by rw [hZ₁0]; exact hlam)
    (fun ξ τ hτ ↦ (hrays ξ τ hτ).1) (fun ξ τ hτ ↦ (hrays ξ τ hτ).2.1)
    (fun ξ τ hτ ↦ (hrays ξ τ hτ).2.2) (fun ξ τ hτ ↦ ((hcommon ξ).2.2 τ hτ).2.1)
    (fun ξ τ hτ ↦ ((hcommon ξ).2.2 τ hτ).2.2)

end Euler.PacketMovingFrame

end

end
