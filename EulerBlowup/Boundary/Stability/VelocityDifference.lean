/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.TwoPointBounds
public import PDE.Fluid.Incompressible.HalfPlane.StreamSize

/-!
# The velocity difference of the two-point equations

## Motivation

The two-point equations of the Hölder components transport a pair of points with the Euler
velocity, and the Boussinesq estimate transports it with the planar velocity. The difference
of the two velocities changes the rate at which the distance of the pair evolves. Is this
change small on every pair, also when one point lies far outside the support? (step 4 of the
Euler outline, the comparison of Part I, Sections 6.4.8 and 6.4.9; question `bb-euler`)

## The idea

On the active disc the perturbative velocity of the two-point equations differs from the
planar Boussinesq velocity `U^B = u_2D(ω + ε̄)` by the velocity difference
`Δv = (ū_E - ū) + (u_E(φ) - ∇^⊥ψ)` of the one-point comparisons
(`SplitHistory.IsSupportedHistory.holderVelocity_sub_eq_velocityDifference`). This module
proves the three fields of `TwoPointComparisons` that concern only velocities, from the
velocity comparisons `exists_profileVelocityComparison` and
`exists_perturbationVelocityComparison` and the decay of the planar velocities.

* On the disc `|x| < R₄ = (4⁴ C_l)⁻¹` of the velocity estimates, `|Δvₗ(x)| ≤ K σ xₗ` and
  `|∂ⱼΔvₖ(x)| ≤ K σ`, `σ = δ + ν^{-γ}`; by the mean value theorem on the convex set
  `quadrant ∩ B(0, R₄)`, `|Δvₖ(x) - Δvₖ(z)| ≤ K σ |x - z|`.
* On the open quadrant, for the far field `w = c̄_l x`,
  `U^E - U^B = ζ(C_l x) Δv + (ζ(C_l x) - 1)(ū + ∇^⊥ψ)`: the Poisson error velocity `u(ε̄)` of
  the numerical profile cancels between `ū = ū^N + u(ε̄)` and `U^B`.
* The planar velocities decay relative to the axes:
  `|ūₗ(x)| + |(∇^⊥ψ)ₗ(x)| ≤ M xₗ ⟨x⟩^{-1/32}`, for the profile through the truncated profile and
  its tail, and for the perturbation through its weighted class.

On a pair leaving the active disc, `(x, z)` with `|x| ≤ 2 S(t)` and `|z| > 2 S(t) + 2 L + 1`,
the increment of `U^E - U^B` is then `O(σ |x - z|)`: by the mean value theorem when
`|z| ≤ 2 |x|`, and from the one-point bounds and `|x - z| ≥ |z|/2` otherwise, with
`⟨z⟩^{-1/32} ≤ ν^{-γ}` since `|z| ≥ 2ν`. For another far field the increment need not be
small: for `w = λ x` with `λ ≠ c̄_l` the gap-rate modulus tends to `|λ - c̄_l|/2` on distant
pairs.

## Main results

All three fields are proved for `γ ≤ 1/32`, with `K ≥ 0` and `ν₁ ≥ 1` chosen before `ν`, `δ`,
the history and the time, for all profiles with `P.Spec`, all data and budgets with the bundle
`Certificates P D B` and all `b` with `ModeVorticityCertificates D b`.

* `exists_velocityDifferenceComparison`: the field `velocity`, `|Δvₗ(y)| ≤ K σ yₗ` at the
  points of the quadrant with `|y| ≤ 2 S(t)`.
* `exists_gapRateComparison`: the field `gapRate`, the change of the gap rate by `Δv` on the
  pairs of the active disc is at most `K σ`.
* `exists_gapRateMixedComparison`: the field `gapRateMixed`, the change of the gap rate by
  `U^E - U^B` on the pairs with one point within `2 S(t)` and the other beyond the active disc
  is at most `K σ`, for the far field `w = c̄_l x` and a cutoff `ζ` equal to `1` on the ball of
  radius `1/1024` and `0` beyond `r ≤ 1/512`.
* `exists_velocityDifference_le`: on `|x| < R₄`, `Δv` is `C¹`, `|Δvₗ(x)| ≤ K σ xₗ` and
  `|∂ⱼΔvₖ(x)| ≤ K σ`; `SplitHistory.IsComparisonPoint.abs_velocityDifference_le`,
  `SplitHistory.IsComparisonPoint.contDiffAt_velocityDifference`: the same at one comparison
  point from the two velocity comparisons.
* `exists_abs_profileVelocity_le`, `exists_abs_planarStreamVelocity_le`: the decay of the
  planar velocities of the profile and of the perturbation relative to the axes.
* `SplitHistory.IsComparisonPoint.holderVelocity_sub_apply`: the formula for `U^E - U^B` on
  the open quadrant for the far field `w = c̄_l x`.
* `SplitHistory.IsSupportedHistory.norm_lt_cutoffRadius_of_le_activeRadius`,
  `SplitHistory.two_mul_support_le_activeRadius`: the active disc lies inside `|x| < R₄` and
  contains `|x| ≤ 2 S(t)`; `holderGapLipschitz_add_le`: the sum of the Lipschitz constants of
  the gap rates is at most `7`; `FrozenProfile.Spec.contDiffAt_velocity`: the velocity of the
  profile is `C¹` on the open upper half-plane.

## Relations

The two velocity comparisons are `exists_profileVelocityComparison` and
`exists_perturbationVelocityComparison` (`InnerComparisons.lean`). The velocity difference
`SplitHistory.velocityDifference` is defined in `ForcingComparison.lean`, and the gap-rate
modulus is bounded by `holderGapRateModulus_le_of_lipschitz`
(`BoussinesqBlowup/Boundary/Stability/HolderLargeDistance.lean`). The decay of the planar
velocities uses `exists_decay_of_mul` and `exists_decay_of_source`
(`Velocity/HessianExpansion.lean`) and
`SplitHistory.IsSupportedHistory.perturbation_omega_mem_weighted` (`Rate.lean`).

`exists_twoPointComparisons` (`InnerInputs.lean`) uses the three fields.
`WeightTransport.lean` and `StrainForcingComparison.lean` use `exists_velocityDifference_le`;
`WeightTransport.lean` and `ComparisonForcingHolder.lean` use
`SplitHistory.IsSupportedHistory.norm_lt_cutoffRadius_of_le_activeRadius`.

## What stays open

Nothing in this module beyond its hypotheses: `P.Spec`, the bundle and
`ModeVorticityCertificates D b`. The constants `K` and `ν₁` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Sections 6.4.8 and 6.4.9, (6.61).
-/

@[expose] public noncomputable section

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow
open scoped Topology ENNReal

set_option linter.missingDocs true

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
  {χ : ℝ → ℝ} {ν : ℝ}

/-! ### Regularity -/

/-- The velocity of the Boussinesq profile is `C¹` at the points of the open upper half-plane. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.contDiffAt_velocity (hP : P.Spec)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) : ContDiffAt ℝ 1 P.velocity x := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have h2 : ContDiffAt ℝ (1 + 1) P.streamFunction x :=
    (hP.streamFunction_regular.contDiffAt hH).of_le (by norm_num)
  exact (contDiffAt_planarStreamVelocity h2).congr_of_eventuallyEq
    (eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) fun y hy ↦ P.velocity_eqOn hy)

namespace SplitHistory

variable {ψ : ℝ^2 → ℝ} {t : ℝ} {x : ℝ^2}

/-- The velocity difference is `C¹` at a comparison point. -/
theorem IsComparisonPoint.contDiffAt_velocityDifference (hP : P.Spec)
    (h : S.IsComparisonPoint P D χ ν ψ t x)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) :
    ContDiffAt ℝ 1 (S.velocityDifference P ψ t) x := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem h.mem
  have hu : ContDiffAt ℝ 1 (rescaledVelocity (S.scale t) (S.stream t)) x := by
    rw [h.velocity]
    exact h.remainderVelocity.add h.modeVelocity
  have hv : ContDiffAt ℝ 1 (planarStreamVelocity ψ) x :=
    contDiffAt_planarStreamVelocity ((hψ.contDiffOn.contDiffAt hH).of_le (by norm_num))
  exact (h.profileVelocity.sub (hP.contDiffAt_velocity h.mem)).add (hu.sub hv)

/-- **The velocity difference from the two velocity comparisons** at a comparison point: if the
3D velocities of the truncated profile and of the perturbation are `ε`-close to `ū` and `∇^⊥ψ` at
`x`, then `|Δvₗ(x)| ≤ 2 ε xₗ` and `|∂ⱼΔvₖ(x)| ≤ 2 ε`. -/
theorem IsComparisonPoint.abs_velocityDifference_le (hP : P.Spec)
    (h : S.IsComparisonPoint P D χ ν ψ t x)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {ε : ℝ}
    (hPV : IsVelocityClose (rescaledVelocity (S.scale t) (S.profileStream t)) P.velocity ε x)
    (hUV : IsVelocityClose (rescaledVelocity (S.scale t) (S.stream t)) (planarStreamVelocity ψ)
      ε x) :
    (|S.velocityDifference P ψ t x 0| ≤ 2 * ε * x 0 ∧
      |S.velocityDifference P ψ t x 1| ≤ 2 * ε * x 1) ∧
    ∀ j k : Fin 2, |(∂[j] fun y ↦ S.velocityDifference P ψ t y k) x| ≤ 2 * ε := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem h.mem
  have hc : ∀ {u : ℝ^2 → ℝ^2}, ContDiffAt ℝ 1 u x → ∀ k : Fin 2,
      DifferentiableAt ℝ (fun y ↦ u y k) x := fun hu k ↦
    (EuclideanSpace.proj k : ℝ^2 →L[ℝ] ℝ).differentiableAt.comp x
      (hu.differentiableAt one_ne_zero)
  have hu : ContDiffAt ℝ 1 (rescaledVelocity (S.scale t) (S.stream t)) x := by
    rw [h.velocity]
    exact h.remainderVelocity.add h.modeVelocity
  have hv : ContDiffAt ℝ 1 (planarStreamVelocity ψ) x :=
    contDiffAt_planarStreamVelocity ((hψ.contDiffOn.contDiffAt hH).of_le (by norm_num))
  have hū := hP.contDiffAt_velocity h.mem
  refine ⟨⟨?_, ?_⟩, fun j k ↦ ?_⟩
  · have e := abs_add_le
      (rescaledVelocity (S.scale t) (S.profileStream t) x 0 - P.velocity x 0)
      (rescaledVelocity (S.scale t) (S.stream t) x 0 - planarStreamVelocity ψ x 0)
    simp only [velocityDifference, PiLp.add_apply, PiLp.sub_apply]
    linarith [hPV.horizontal, hUV.horizontal]
  · have e := abs_add_le
      (rescaledVelocity (S.scale t) (S.profileStream t) x 1 - P.velocity x 1)
      (rescaledVelocity (S.scale t) (S.stream t) x 1 - planarStreamVelocity ψ x 1)
    simp only [velocityDifference, PiLp.add_apply, PiLp.sub_apply]
    linarith [hPV.vertical, hUV.vertical]
  · have e : (fun y ↦ S.velocityDifference P ψ t y k) = fun y ↦
        (rescaledVelocity (S.scale t) (S.profileStream t) y k - P.velocity y k) +
          (rescaledVelocity (S.scale t) (S.stream t) y k - planarStreamVelocity ψ y k) := by
      funext y
      simp only [velocityDifference, PiLp.add_apply, PiLp.sub_apply]
    have d₁ : DifferentiableAt ℝ (fun y ↦
        rescaledVelocity (S.scale t) (S.profileStream t) y k - P.velocity y k) x :=
      (hc h.profileVelocity k).sub (hc hū k)
    have d₂ : DifferentiableAt ℝ (fun y ↦
        rescaledVelocity (S.scale t) (S.stream t) y k - planarStreamVelocity ψ y k) x :=
      (hc hu k).sub (hc hv k)
    rw [e, partialDeriv_add d₁ d₂, partialDeriv_sub (hc h.profileVelocity k) (hc hū k),
      partialDeriv_sub (hc hu k) (hc hv k)]
    have e2 := abs_add_le
      ((∂[j] fun y ↦ rescaledVelocity (S.scale t) (S.profileStream t) y k) x -
        (∂[j] fun y ↦ P.velocity y k) x)
      ((∂[j] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y k) x -
        (∂[j] fun y ↦ planarStreamVelocity ψ y k) x)
    linarith [hPV.partialDeriv j k, hUV.partialDeriv j k]

end SplitHistory

/-! ### The velocity difference on the disc of the velocity estimates -/

/-- **The velocity difference on `|x| < R₄`**, from `P.Spec`, the bundle and the hypothesis
`ModeVorticityCertificates D b`, for `γ ≤ 1/32`: under the bootstrap premise on `[0, t]`, for every
half-plane stream `ψ` of `ω`, at every point of the quadrant with `|x| < R₄`, `Δv` is `C¹`,
`|Δvₗ(x)| ≤ K σ xₗ` and `|∂ⱼΔvₖ(x)| ≤ K σ`, from the profile and the perturbation velocity
comparisons. -/
theorem exists_velocityDifference_le (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {ν₂ γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t →
        ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        ∀ x ∈ quadrant, ‖x‖ < cutoffRadius (S.scale t) 4 →
          ContDiffAt ℝ 1 (S.velocityDifference P ψ t) x ∧
          (|S.velocityDifference P ψ t x 0| ≤ K * (δ + ν ^ (-γ)) * x 0 ∧
            |S.velocityDifference P ψ t x 1| ≤ K * (δ + ν ^ (-γ)) * x 1) ∧
          ∀ j k : Fin 2, |(∂[j] fun y ↦ S.velocityDifference P ψ t y k) x| ≤
            K * (δ + ν ^ (-γ)) := by
  obtain ⟨K₁, ν₁, hK₁, hν₁, h₁⟩ := exists_profileVelocityComparison (D := D) (ν₂ := ν₂) hP
    (χ := χ) hγ
  obtain ⟨K₂, ν₂', hK₂, hν₂', h₂⟩ := exists_perturbationVelocityComparison (χ := χ) (ν₂ := ν₂)
    hP C hV hγ
  refine ⟨2 * (K₁ + K₂), max ν₁ ν₂', by positivity, hν₁.trans (le_max_left _ _),
    fun ν hν δ hδ S t ht ψ hψ x hx hxR ↦ ?_⟩
  have hν1 : ν₁ ≤ ν := (le_max_left _ _).trans hν
  have hν2 : ν₂' ≤ ν := (le_max_right _ _).trans hν
  have hδ1 : δ ≤ ν₁⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hδ2 : δ ≤ ν₂'⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_right _ _))
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hE : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t
      ⟨ht.mem.1, le_rfl⟩).trans ht.energy_lt.le
  have hct : S.IsComparisonTime P D χ ν ν₂ δ t := ⟨ht.history, ht.mem, hE⟩
  set σ := δ + ν ^ (-γ) with hσ
  have hσ0 : 0 ≤ σ := add_nonneg hS.delta_pos.le (Real.rpow_nonneg hν0.le _)
  have hPV := (h₁ ν hν1 δ hδ1 S t hct).1 x hx hxR
  have hUV := h₂ ν hν2 δ hδ2 S t ht ψ hψ x hx hxR
  have hPV' := hPV.mono (show K₁ * σ ≤ (K₁ + K₂) * σ by nlinarith) hx.1.le hx.2.le
  have hUV' := hUV.mono (show K₂ * σ ≤ (K₁ + K₂) * σ by nlinarith) hx.1.le hx.2.le
  -- `x` is a comparison point
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have hc : 0 < S.scale t := hA.solution.scale_pos t (Icc_subset_lifeSpan hT₀ ht.mem)
  have hcx : S.scale t * x 1 < 1 := by
    have h1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1)
    have hpos : (0 : ℝ) < 4 ^ 4 * S.scale t := by positivity
    have h2 : ‖x‖ * (4 ^ 4 * S.scale t) < 1 := by
      have e := mul_lt_mul_of_pos_right hxR hpos
      rwa [cutoffRadius, inv_mul_cancel₀ hpos.ne'] at e
    nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_nonneg hc.le (norm_nonneg x)]
  have hpt := hS.isComparisonPoint hP C hν0 ht.mem (hE.trans_lt ENNReal.ofReal_lt_top).ne hψ hx.2
    hcx.ne
  obtain ⟨⟨h0, h1⟩, hd⟩ := hpt.abs_velocityDifference_le hP hψ hPV' hUV'
  refine ⟨hpt.contDiffAt_velocityDifference hP hψ, ⟨h0.trans (le_of_eq (by ring)),
    h1.trans (le_of_eq (by ring))⟩, fun j k ↦ (hd j k).trans (le_of_eq (by ring))⟩

/-- **The mean value bound of the velocity difference**: under the conclusions of
`exists_velocityDifference_le` at the points of `quadrant ∩ B(0, R)`, `|Δvₖ(x) - Δvₖ(z)| ≤
2 ε |x - z|` on that convex set. -/
private theorem abs_sub_le_of_partialDeriv_le {V : ℝ^2 → ℝ^2} {R ε : ℝ}
    (hd : ∀ y ∈ quadrant, ‖y‖ < R → ContDiffAt ℝ 1 V y)
    (hb : ∀ y ∈ quadrant, ‖y‖ < R → ∀ j k : Fin 2, |(∂[j] fun y ↦ V y k) y| ≤ ε)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hxR : ‖x‖ < R) (hz : z ∈ quadrant) (hzR : ‖z‖ < R)
    (k : Fin 2) : |V x k - V z k| ≤ 2 * ε * ‖x - z‖ := by
  have hconv : Convex ℝ (quadrant ∩ Metric.ball (0 : ℝ^2) R) :=
    Boussinesq.BoundaryBlowup.convex_quadrant.inter (convex_ball _ _)
  have hmem : ∀ {y : ℝ^2}, y ∈ quadrant → ‖y‖ < R → y ∈ quadrant ∩ Metric.ball (0 : ℝ^2) R :=
    fun hy hyR ↦ ⟨hy, by simpa using hyR⟩
  have hdk : ∀ y ∈ quadrant ∩ Metric.ball (0 : ℝ^2) R, DifferentiableAt ℝ (fun y ↦ V y k) y :=
    fun y hy ↦ (EuclideanSpace.proj k : ℝ^2 →L[ℝ] ℝ).differentiableAt.comp y
      ((hd y hy.1 (by simpa using hy.2)).differentiableAt one_ne_zero)
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le (f := fun y ↦ V y k) (C := 2 * ε) hdk
    (fun y hy ↦ (norm_fderiv_le_sum_norm_partialDeriv _ y).trans (by
      have hyR : ‖y‖ < R := by simpa using hy.2
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hb y hy.1 hyR 0 k, hb y hy.1 hyR 1 k])) (hmem hz hzR) (hmem hx hxR)
  rwa [Real.norm_eq_abs] at h


/-- On the horizon of a supported history with `4 L < ν`, the active disc lies inside the disc
`|x| < R₄` of the velocity estimates. -/
theorem SplitHistory.IsSupportedHistory.norm_lt_cutoffRadius_of_le_activeRadius {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hνL : 4 * B.spaceTime.support < ν) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) {y : ℝ^2} (hy : ‖y‖ ≤ S.activeRadius B t) :
    ‖y‖ < cutoffRadius (S.scale t) 4 := by
  obtain ⟨hc, hcR⟩ := h.scale_mul_activeRadius_lt hνL ht
  rw [cutoffRadius, ← one_div, lt_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hy hc.le]

/-- `2 S(t)` lies inside the active radius. -/
theorem SplitHistory.two_mul_support_le_activeRadius (S : SplitHistory) (B : Budgets D) (t : ℝ) :
    2 * S.support t ≤ S.activeRadius B t := by
  have := le_max_right B.spaceTime.support 0
  simp only [SplitHistory.activeRadius]
  linarith

/-! ### The fields `velocity` and `gapRate` -/

/-- **The field `velocity` of `TwoPointComparisons`**, Part I, Section 6.4.9: from `P.Spec`, the
bundle and the hypothesis `ModeVorticityCertificates D b`, for `γ ≤ 1/32`, under the bootstrap
premise on `[0, t]`, `|Δvₗ(y)| ≤ K σ yₗ` at the points of the quadrant with `|y| ≤ 2 S(t)`. It is
`exists_velocityDifference_le` on the smaller disc: `2 S(t)` lies inside the active radius,
which lies inside `|x| < R₄`. -/
theorem exists_velocityDifferenceComparison (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {ν₂ γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        ∀ y ∈ quadrant, ‖y‖ ≤ 2 * S.support t →
          |S.velocityDifference P ψ t y 0| ≤ K * (δ + ν ^ (-γ)) * y 0 ∧
            |S.velocityDifference P ψ t y 1| ≤ K * (δ + ν ^ (-γ)) * y 1 := by
  obtain ⟨K, ν₁, hK, hν₁, h⟩ := exists_velocityDifference_le (χ := χ) hP C hV (ν₂ := ν₂) hγ
  refine ⟨K, max ν₁ (4 * B.spaceTime.support + 1), hK, hν₁.trans (le_max_left _ _),
    fun ν hν δ hδ S t ht ψ hψ y hy hyS ↦ ?_⟩
  have hνL : 4 * B.spaceTime.support < ν := by
    have := le_max_right ν₁ (4 * B.spaceTime.support + 1); linarith
  have hδ1 : δ ≤ ν₁⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  exact (h ν ((le_max_left _ _).trans hν) δ hδ1 S t ht ψ hψ y hy
    (ht.history.toIsSupportedHistory.norm_lt_cutoffRadius_of_le_activeRadius hνL ht.mem
      (hyS.trans (S.two_mul_support_le_activeRadius B t)))).2.1

/-- The sum of the Lipschitz constants of the gap rates is at most `7`. -/
theorem holderGapLipschitz_add_le (j : Fin 3) :
    holderGapLipschitz j 0 + holderGapLipschitz j 1 ≤ 7 := by
  fin_cases j <;> norm_num [holderGapLipschitz]

/-- **The field `gapRate` of `TwoPointComparisons`**, Part I, Section 6.4.9: from `P.Spec`, the
bundle and the hypothesis `ModeVorticityCertificates D b`, for `γ ≤ 1/32`, under the bootstrap
premise on `[0, t]`, on the pairs of the active disc the change of the gap rate by `Δv` is at most
`K σ`: by the mean value theorem `|Δvₖ(x) - Δvₖ(z)| ≤ 2 K₀ σ |x - z|`, and the modulus is of order
`|Δv(x) - Δv(z)| / |x - z|` (`holderGapRateModulus_le_of_lipschitz`). -/
theorem exists_gapRateComparison (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {ν₂ γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
        ∀ q ∈ (EnergyComponent.holder j).domain,
          (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) →
          ‖q.1‖ ≤ S.activeRadius B t → ‖q.2‖ ≤ S.activeRadius B t →
          holderGapRateModulus j (q.1 - q.2)
              (S.velocityDifference P ψ t q.1 - S.velocityDifference P ψ t q.2) ≤
            K * (δ + ν ^ (-γ)) := by
  obtain ⟨K, ν₁, hK, hν₁, h⟩ := exists_velocityDifference_le (χ := χ) hP C hV (ν₂ := ν₂) hγ
  refine ⟨14 * K, max ν₁ (4 * B.spaceTime.support + 1), by positivity,
    hν₁.trans (le_max_left _ _), fun ν hν δ hδ S t ht ψ hψ j q hq _ h1 h2 ↦ ?_⟩
  have hνL : 4 * B.spaceTime.support < ν := by
    have := le_max_right ν₁ (4 * B.spaceTime.support + 1); linarith
  have hνν₁ : ν₁ ≤ ν := (le_max_left _ _).trans hν
  have hδ1 : δ ≤ ν₁⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hs := ht.history.toIsSupportedHistory
  have hν0 : 0 < ν := by linarith
  have hσ : 0 ≤ K * (δ + ν ^ (-γ)) :=
    mul_nonneg hK (add_nonneg hs.delta_pos.le (Real.rpow_nonneg hν0.le _))
  have hR1 := hs.norm_lt_cutoffRadius_of_le_activeRadius hνL ht.mem h1
  have hR2 := hs.norm_lt_cutoffRadius_of_le_activeRadius hνL ht.mem h2
  have hLip : ∀ k, |(S.velocityDifference P ψ t q.1 - S.velocityDifference P ψ t q.2) k| ≤
      2 * (K * (δ + ν ^ (-γ))) * ‖q.1 - q.2‖ := fun k ↦ by
    rw [PiLp.sub_apply]
    exact abs_sub_le_of_partialDeriv_le (fun y hy hyR ↦ (h ν hνν₁ δ hδ1 S t ht ψ hψ y hy hyR).1)
      (fun y hy hyR ↦ (h ν hνν₁ δ hδ1 S t ht ψ hψ y hy hyR).2.2) hq.1 hR1 hq.2.1 hR2 k
  have hm := holderGapRateModulus_le_of_lipschitz j (sub_ne_zero.2 hq.2.2) hLip
  have hL := holderGapLipschitz_add_le j
  have hL0 : 0 ≤ holderGapLipschitz j 0 + holderGapLipschitz j 1 := by
    fin_cases j <;> norm_num [holderGapLipschitz]
  calc _ ≤ _ := hm
    _ ≤ 7 * (2 * (K * (δ + ν ^ (-γ)))) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = 14 * K * (δ + ν ^ (-γ)) := by ring

/-! ### The decay of the planar velocities -/

/-- **The decay of the Boussinesq profile velocity relative to the axes**: from `P.Spec` and a
truncation cutoff, `|ūₗ(y)| ≤ M yₗ ⟨y⟩^{-1/32}` on the open quadrant. The profile vorticity is the
truncated profile `ω̄₀ = χ ω̄` of `ν = 1`, in the weighted class of (6.61a), plus the tail
`ω̄ - ω̄₀`, an `X₁` source (`exists_decay_of_mul`, `exists_decay_of_source`). -/
theorem exists_abs_profileVelocity_le (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ M, 0 ≤ M ∧ ∀ y ∈ quadrant,
      |P.velocity y 0| ≤ M * y 0 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
        |P.velocity y 1| ≤ M * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨Cv, hCv, hdm⟩ := exists_decay_of_mul
  obtain ⟨MP, hMP, hPM⟩ := exists_sourceNorm_truncatedProfile_le hP hχ
  obtain ⟨CT, hCT, hT⟩ := exists_sourceNorm_vorticity_sub_truncatedProfile_le hP hχ
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_source
  set Mt := CT * (1 : ℝ) ^ (-(1 / 4) : ℝ) with hMtdef
  have hMt : 0 ≤ Mt := mul_nonneg hCT (Real.rpow_nonneg zero_le_one _)
  refine ⟨Cv * MP + Cd * Mt, by positivity, fun y hy ↦ ?_⟩
  set ωp := (truncatedProfile P χ 1).1 with hωpdef
  set ωp' := PDE.Analysis.evenReflection ωp with hωp'def
  have he : ∀ z : ℝ^2, 0 ≤ z 1 → ωp' z = ωp z := fun z hz ↦
    PDE.Analysis.evenReflection_of_nonneg hz
  obtain ⟨hPX, -⟩ := hPM 1 le_rfl
  have hc' : ContinuousOn ωp' {z | 0 ≤ z 1} :=
    (continuousOn_truncatedProfile_fst hP hχ 1).congr fun z hz ↦ he z hz
  have hodd' : ∀ z : ℝ^2, 0 ≤ z 1 →
      ωp' (PDE.Common.coordinateReflection 0 z) = -ωp' z := fun z hz ↦ by
    have hz' : 0 ≤ (PDE.Common.coordinateReflection (0 : Fin 2) z) 1 := by
      rw [PDE.Common.coordinateReflection_apply_of_ne 0 1 (by decide) z]
      exact hz
    rw [he _ hz', he z hz]
    exact isTangentiallyOdd_truncatedProfile_fst hP z hz
  have hw : EqOn (fun z ↦ ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) * ωp z)
      (fun z ↦ ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) * ωp' z) quadrant := fun z hz ↦ by
    simp only [he z hz.2.le]
  have hn : sourceNorm (fun z ↦ ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) * ωp' z) ≤ ENNReal.ofReal MP := by
    rw [← sourceNorm_congr hw]; exact hPX
  have hψp : IsHalfPlaneStream ωp' (GreenFunction.quadrantPotential ωp') :=
    isHalfPlaneStream_quadrantPotential_of_mul hMP hc' hodd' hn
  obtain ⟨-, hp1, hp0, -⟩ := hdm hMP hc' hodd' hn y hy.2
  -- the tail `ω̄ - ω̄₀`
  set f : ℝ^2 → ℝ := fun z ↦ P.vorticity z - ωp z with hfdef
  have hfs : IsSource f Mt :=
    { nonneg := hMt
      continuousOn := hP.vorticity_regular.contDiffOn.continuousOn.sub
        (continuousOn_truncatedProfile_fst hP hχ 1)
      odd := fun z hz ↦ by
        simp only [hfdef, hωpdef, hP.symmetric.vorticity_odd z hz,
          isTangentiallyOdd_truncatedProfile_fst (χ := χ) (ν := 1) hP z hz]
        ring
      norm_le := hT 1 le_rfl }
  have hψf := hfs.isHalfPlaneStream.congr_vorticity (ω' := fun z ↦ P.vorticity z - ωp' z)
    fun z (hz : 0 < z 1) ↦ by simp only [hfdef, he z hz.le]
  have hH : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 y :=
    FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy.2)
  have hgerm : (fun z ↦ P.streamFunction z - GreenFunction.quadrantPotential ωp' z) =ᶠ[𝓝 y]
      GreenFunction.quadrantPotential f :=
    Filter.mem_of_superset hH fun z hz ↦ (hP.stream.sub hψp).eqOn hψf hz
  obtain ⟨hf2, hf1, hf0, -⟩ := hdec hfs y hy.2
  have hcl : IsVelocityClose (planarStreamVelocity (GreenFunction.quadrantPotential ωp'))
      (planarStreamVelocity P.streamFunction) (Cd * Mt * (1 + ‖y‖) ^ (-(1 / 32) : ℝ)) y := by
    refine isVelocityClose_planarStreamVelocity (hP.stream.contDiffOn.contDiffAt hH)
      (hψp.contDiffOn.contDiffAt hH) (hfs.isHalfPlaneStream.contDiffOn.contDiffAt hH) hgerm
      ?_ ?_ fun j k ↦ hf2 k j
    · calc _ ≤ Cd * Mt * |y 0| * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := hf1
        _ = Cd * Mt * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) * y 0 := by rw [abs_of_pos hy.1]; ring
    · calc _ ≤ Cd * Mt * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := hf0
        _ = Cd * Mt * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) * y 1 := by ring
  have hv := P.velocity_eqOn (show y ∈ upperHalfPlane from hy.2)
  have hρ : 0 ≤ (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [hv]
  constructor
  · have e1 := abs_sub_abs_le_abs_sub (planarStreamVelocity P.streamFunction y 0)
      (planarStreamVelocity (GreenFunction.quadrantPotential ωp') y 0)
    have e2 := hcl.horizontal
    rw [abs_sub_comm] at e2
    rw [planarStreamVelocity_apply_zero (GreenFunction.quadrantPotential ωp'), abs_neg] at e1
    rw [planarStreamVelocity_apply_zero (GreenFunction.quadrantPotential ωp')] at e2
    have e3 : |(∂[(1 : Fin 2)] (GreenFunction.quadrantPotential ωp')) y| ≤
        Cv * MP * y 0 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by
      rw [← abs_of_pos hy.1]; exact hp1
    nlinarith
  · have e1 := abs_sub_abs_le_abs_sub (planarStreamVelocity P.streamFunction y 1)
      (planarStreamVelocity (GreenFunction.quadrantPotential ωp') y 1)
    have e2 := hcl.vertical
    rw [abs_sub_comm] at e2
    rw [planarStreamVelocity_apply_one (GreenFunction.quadrantPotential ωp')] at e1 e2
    nlinarith

/-- **The decay of the planar velocity of the perturbation relative to the axes**: from `P.Spec`,
the bundle and the hypothesis `ModeVorticityCertificates D b`, under the bootstrap premise on
`[0, t]`, for every half-plane stream `ψ` of `ω`, `|(∇^⊥ψ)ₗ(y)| ≤ M yₗ ⟨y⟩^{-1/32}` on the open
quadrant: `ω` is in the weighted class of (6.61a) (`perturbation_omega_mem_weighted`) and `ψ` is the
quadrant potential of its even extension on the closed upper half-plane. -/
theorem exists_abs_planarStreamVelocity_le (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {ν₂ : ℝ} :
    ∃ M ν₁, 0 ≤ M ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ y ∈ quadrant,
          |planarStreamVelocity ψ y 0| ≤ M * y 0 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ∧
            |planarStreamVelocity ψ y 1| ≤ M * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨Cm, hCm, hdm⟩ := exists_decay_of_mul
  obtain ⟨CV, ν₁, hν₁, hFV⟩ := finiteRankVorticityBound_of_certificates hP C hV (χ := χ)
    (ν₂ := ν₂) (ν₁ := 1) le_rfl
  have hM0 := perturbationClassBound_nonneg CV
  refine ⟨Cm * perturbationClassBound CV, ν₁, by positivity, hν₁,
    fun ν hν δ hδ S t ht ψ hψ y hy ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  obtain ⟨hEt, hV₁, hV₂⟩ := ht.finiteRankPart_omega_le C hFV hν hδ
  obtain ⟨hwX, -⟩ := hS.perturbation_omega_mem_weighted hP ht.mem hEt hV₁ hV₂
  have hIS := hS.isSupportedRescaledStream_perturbation hP hν0 ht.mem
  set ω := (S.perturbation P χ ν t).omega with hωdef
  set ω' := PDE.Analysis.evenReflection ω with hω'def
  have hω' : ∀ z : ℝ^2, 0 ≤ z 1 → ω z = ω' z := fun z hz ↦
    (PDE.Analysis.evenReflection_of_nonneg hz).symm
  have hq : EqOn (fun z ↦ ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) * ω z)
      (fun z ↦ ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) * ω' z) quadrant := fun z hz ↦ by
    simp only [hω' z hz.2.le]
  have hn : sourceNorm (fun z ↦ ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) * ω' z) ≤
      ENNReal.ofReal (perturbationClassBound CV) := by
    rw [← sourceNorm_congr hq]; exact hwX
  have hψq : IsHalfPlaneStream ω' (GreenFunction.quadrantPotential ω') :=
    isHalfPlaneStream_quadrantPotential_of_mul hM0 hIS.continuous.continuousOn hIS.odd hn
  have hψ' : IsHalfPlaneStream ω' ψ :=
    hψ.congr_vorticity fun z (hz : 0 < z 1) ↦ (hω' z hz.le).symm
  have hH : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 y :=
    FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy.2)
  have hev : ψ =ᶠ[𝓝 y] GreenFunction.quadrantPotential ω' :=
    Filter.mem_of_superset hH fun z hz ↦ hψ'.eqOn hψq hz
  obtain ⟨-, h1, h0, -⟩ := hdm hM0 hIS.continuous.continuousOn hIS.odd hn y hy.2
  rw [planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one,
    (hev.partialDeriv 1).eq_of_nhds, (hev.partialDeriv 0).eq_of_nhds, abs_neg]
  exact ⟨h1.trans (le_of_eq (by rw [abs_of_pos hy.1])), h0⟩

/-! ### The field `gapRateMixed` -/

/-- **The perturbative velocity against the planar Boussinesq velocity for the far field
`w = c̄_l x`**: at a time with a comparison point, at every point `y` of the open quadrant,
`(U^E - U^B)ₗ(y) = ζ(C_l y) Δvₗ(y) + (ζ(C_l y) - 1)(ū + ∇^⊥ψ)ₗ(y)`. The cut-off field is
`c̄_l y + ζ (ū_E + u_E(φ))`, `b_N = c̄_l y + ū^N` and `U^B = ∇^⊥ψ + u(ε̄)`, and the Poisson error
velocity cancels against `ū = ū^N + u(ε̄)`. -/
theorem SplitHistory.IsComparisonPoint.holderVelocity_sub_apply (hP : P.Spec) {ψ : ℝ^2 → ℝ}
    {t : ℝ} {x : ℝ^2} (h : S.IsComparisonPoint P D χ ν ψ t x) {ζ : ℝ^2 → ℝ} {w : ℝ^2 → ℝ^2}
    (hw : ∀ y ∈ quadrant, w y = P.spatialRate • y) {y : ℝ^2} (hy : y ∈ quadrant) (l : Fin 2) :
    (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) y l =
      ζ (S.scale t • y) * S.velocityDifference P ψ t y l +
        (ζ (S.scale t • y) - 1) * (P.velocity y l + planarStreamVelocity ψ y l) := by
  have hy0 : 0 ≤ y 1 := hy.2.le
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy.2)
  obtain ⟨hv0, hv1⟩ := hP.velocity_eq_add hy0
  have hψ0 : partialDerivWithin 0 ψ {z | 0 ≤ z 1} y = (∂[(0 : Fin 2)] ψ) y :=
    partialDerivWithin_of_mem_nhds 0 hH
  have hψ1 : partialDerivWithin 1 ψ {z | 0 ≤ z 1} y = (∂[(1 : Fin 2)] ψ) y :=
    partialDerivWithin_of_mem_nhds 1 hH
  have hu := congrFun h.velocity y
  have htr := congrFun h.transport y
  have hcl := h.cl
  fin_cases l
  · have e0 := congrArg (fun v : ℝ^2 ↦ v 0) hu
    have e1 := congrArg (fun v : ℝ^2 ↦ v 0) htr
    simp only [PiLp.add_apply] at e0 e1
    simp only [SplitHistory.holderVelocity, cutoffField, hw y hy, SplitHistory.velocityDifference,
      FrozenProfile.numericalTransport, FrozenProfile.modifiedVelocityField, profileTransport,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply, e1,
      FrozenProfile.modifiedVelocity, Pi.add_apply, streamVelocity, hψ1, hv0,
      planarStreamVelocity_apply_zero, Fin.zero_eta] at e0 ⊢
    simp only [Matrix.cons_val_zero] at *
    linear_combination (-ζ (S.scale t • y)) * e0
  · have e0 := congrArg (fun v : ℝ^2 ↦ v 1) hu
    have e1 := congrArg (fun v : ℝ^2 ↦ v 1) htr
    simp only [PiLp.add_apply] at e0 e1
    simp only [SplitHistory.holderVelocity, cutoffField, hw y hy, SplitHistory.velocityDifference,
      FrozenProfile.numericalTransport, FrozenProfile.modifiedVelocityField, profileTransport,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply, e1,
      FrozenProfile.modifiedVelocity, Pi.add_apply, streamVelocity, hψ0, hv1,
      planarStreamVelocity_apply_one, Fin.mk_one] at e0 ⊢
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at *
    linear_combination (-ζ (S.scale t • y)) * e0


/-- **The field `gapRateMixed` of `TwoPointComparisons`**, Part I, Sections 6.4.8 and 6.4.9: from
`P.Spec`, the bundle and the hypothesis `ModeVorticityCertificates D b`, for `γ ≤ 1/32`, a cutoff
`ζ` equal to `1` on the ball of radius `1/1024` and `0` beyond `r ≤ 1/512` and the far field
`w = c̄_l x`, under the bootstrap premise on `[0, t]`, on the pairs with a point `x` within
`2 S(t)` and the other `z` beyond the active disc the change of the gap rate by `U^E - U^B` is at
most `K σ`. With `U^E - U^B = ζ Δv + (ζ - 1)(ū + ∇^⊥ψ)`: if `|z| ≤ 2 |x|` both points lie in
`|y| ≤ 4 S(t)`, where `ζ = 1`, and the mean value bound of `Δv` applies; otherwise
`|x - z| ≥ |z|/2`, `|Δvₗ(x)| ≤ K σ xₗ`, `ζ(C_l z) ≠ 0` only inside `|z| < R₄`, where
`|Δvₗ(z)| ≤ K σ zₗ`, and `|ūₗ + (∇^⊥ψ)ₗ|(z) ≤ M zₗ ⟨z⟩^{-1/32} ≤ M zₗ ν^{-γ}` since `|z| ≥ 2ν`. -/
theorem exists_gapRateMixedComparison (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {ν₂ γ : ℝ} (hγ : γ ≤ 1 / 32) (ζ : ℝ^2 → ℝ)
    (w : ℝ^2 → ℝ^2) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ r, PDE.Analysis.IsBallCutoff ζ (1 / 1024) r → r ≤ 1 / 512 →
      (∀ y ∈ quadrant, w y = P.spatialRate • y) →
      ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
        ∀ q ∈ (EnergyComponent.holder j).domain,
          (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) →
          (S.activeRadius B t < ‖q.1‖ ∨ S.activeRadius B t < ‖q.2‖) →
          holderGapRateModulus j (q.1 - q.2)
              ((S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.1 -
                (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.2) ≤
            K * (δ + ν ^ (-γ)) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, le_rfl, fun r _ _ _ ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨K₀, ν₀, hK₀, hν₀, hΔ⟩ := exists_velocityDifference_le (χ := χ) hP C hV (ν₂ := ν₂) hγ
  obtain ⟨MP, hMP, hPt⟩ := exists_abs_profileVelocity_le hP hχ
  obtain ⟨Mψ, νψ, hMψ, hνψ, hψt⟩ := exists_abs_planarStreamVelocity_le (χ := χ) hP C hV
    (ν₂ := ν₂)
  set M := MP + Mψ with hMdef
  have hM0 : 0 ≤ M := add_nonneg hMP hMψ
  refine ⟨7 * (3 * K₀ + 2 * M), max (max ν₀ νψ) (4 * B.spaceTime.support + 1), by positivity,
    hν₀.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun r hζ hr hw ν hν δ hδ S t ht ψ hψ j q hq hS hact ↦ ?_⟩
  have hν0' : ν₀ ≤ ν := ((le_max_left _ _).trans (le_max_left _ _)).trans hν
  have hνψ' : νψ ≤ ν := ((le_max_right _ _).trans (le_max_left _ _)).trans hν
  have hνL : 4 * B.spaceTime.support < ν := by
    have := le_max_right (max ν₀ νψ) (4 * B.spaceTime.support + 1); linarith
  have hν1 : 1 ≤ ν := hν₀.trans hν0'
  have hν0 : 0 < ν := by linarith
  have hδ0' : δ ≤ ν₀⁻¹ := hδ.trans (inv_anti₀ (by linarith)
    ((le_max_left _ _).trans (le_max_left _ _)))
  have hδψ : δ ≤ νψ⁻¹ := hδ.trans (inv_anti₀ (by linarith)
    ((le_max_right _ _).trans (le_max_left _ _)))
  have hs := ht.history.toIsSupportedHistory
  have hE : S.energy P χ ν t ≠ ⊤ :=
    ((le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.mem.1, le_rfl⟩).trans_lt
      (ht.energy_lt.trans ENNReal.ofReal_lt_top)).ne
  set σ := δ + ν ^ (-γ) with hσdef
  have hνγ0 : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  have hσ : 0 ≤ σ := add_nonneg hs.delta_pos.le hνγ0
  have hνγ : ν ^ (-γ) ≤ σ := le_add_of_nonneg_left hs.delta_pos.le
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hs.admissible
  have hc : 0 < S.scale t := hA.solution.scale_pos t (Icc_subset_lifeSpan hT₀ ht.mem)
  have hsmall : S.scale t * (1 + S.support t) < 1 / 4 ^ 6 :=
    (hs.support t ht.mem).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hνS : ν ≤ S.support t := hs.support_ge.trans (S.support_zero_le t)
  have hRS := S.two_mul_support_le_activeRadius B t
  have hcoord : ∀ y : ℝ^2, ∀ k : Fin 2, y k ≤ ‖y‖ := fun y k ↦ (le_abs_self _).trans
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y k)
  -- the one-point and the mean value bounds of `Δv`
  have hΔt := hΔ ν hν0' δ hδ0' S t ht ψ hψ
  have hpt : ∀ y ∈ quadrant, ‖y‖ < cutoffRadius (S.scale t) 4 → ∀ k : Fin 2,
      |S.velocityDifference P ψ t y k| ≤ K₀ * σ * y k := fun y hy hyR k ↦ by
    have h' := (hΔt y hy hyR).2.1
    fin_cases k
    · exact h'.1
    · exact h'.2
  have hlip : ∀ y ∈ quadrant, ∀ z ∈ quadrant, ‖y‖ < cutoffRadius (S.scale t) 4 →
      ‖z‖ < cutoffRadius (S.scale t) 4 → ∀ k : Fin 2,
      |S.velocityDifference P ψ t y k - S.velocityDifference P ψ t z k| ≤
        2 * (K₀ * σ) * ‖y - z‖ := fun y hy z hz hyR hzR k ↦
    abs_sub_le_of_partialDeriv_le (fun y hy hyR ↦ (hΔt y hy hyR).1)
      (fun y hy hyR ↦ (hΔt y hy hyR).2.2) hy hyR hz hzR k
  -- the tails of the planar velocities
  have htail : ∀ z ∈ quadrant, ν ≤ ‖z‖ → ∀ k : Fin 2,
      |P.velocity z k + planarStreamVelocity ψ z k| ≤ M * ν ^ (-γ) * z k := fun z hz hzν k ↦ by
    have hρ : (1 + ‖z‖) ^ (-(1 / 32) : ℝ) ≤ ν ^ (-γ) :=
      (Real.rpow_le_rpow_of_nonpos hν0 (by linarith) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hν1 (by linarith))
    have hzk : 0 < z k := by fin_cases k; exacts [hz.1, hz.2]
    have hP' := hPt z hz
    have hψ' := hψt ν hνψ' δ hδψ S t ht ψ hψ z hz
    have h1 : |P.velocity z k| ≤ MP * z k * (1 + ‖z‖) ^ (-(1 / 32) : ℝ) := by
      fin_cases k; exacts [hP'.1, hP'.2]
    have h2 : |planarStreamVelocity ψ z k| ≤ Mψ * z k * (1 + ‖z‖) ^ (-(1 / 32) : ℝ) := by
      fin_cases k; exacts [hψ'.1, hψ'.2]
    have h3 := abs_add_le (P.velocity z k) (planarStreamVelocity ψ z k)
    have h4 : M * z k * (1 + ‖z‖) ^ (-(1 / 32) : ℝ) ≤ M * z k * ν ^ (-γ) :=
      mul_le_mul_of_nonneg_left hρ (mul_nonneg hM0 hzk.le)
    nlinarith
  -- the comparison point at a point within `2 S(t)` and the cutoff
  have hRS4 : ∀ y : ℝ^2, ‖y‖ ≤ 4 * S.support t → ‖S.scale t • y‖ ≤ 1 / 1024 ∧
      ‖y‖ < cutoffRadius (S.scale t) 4 := fun y hy ↦ by
    have hcy : S.scale t * ‖y‖ ≤ S.scale t * (4 * S.support t) :=
      mul_le_mul_of_nonneg_left hy hc.le
    norm_num at hsmall
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]; nlinarith
    · rw [cutoffRadius, ← one_div, lt_div_iff₀ (by positivity)]; nlinarith
  have hkey : ∀ a ∈ quadrant, ∀ z ∈ quadrant, ‖a‖ ≤ 2 * S.support t →
      S.activeRadius B t < ‖z‖ → ∀ k : Fin 2,
      |(S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) a k -
          (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) z k| ≤
        (3 * K₀ + 2 * M) * σ * ‖a - z‖ := by
    intro a ha z hz haS hzR k
    have hcp := hs.isComparisonPoint_of_le_activeRadius hP C hν0 hνL ht.mem hE hψ ha
      (haS.trans hRS)
    have hfa := hcp.holderVelocity_sub_apply hP (ζ := ζ) hw ha k
    have hfz := hcp.holderVelocity_sub_apply hP (ζ := ζ) hw hz k
    obtain ⟨ha1, haR⟩ := hRS4 a (by linarith)
    rw [hζ.eq_one _ ha1, sub_self, zero_mul, add_zero, one_mul] at hfa
    have hzν : ν ≤ ‖z‖ := by linarith
    by_cases hz2 : ‖z‖ ≤ 2 * ‖a‖
    · -- both points in `|y| ≤ 4 S(t)`: the mean value bound
      obtain ⟨hz1, hzR4⟩ := hRS4 z (by linarith)
      rw [hζ.eq_one _ hz1, sub_self, zero_mul, add_zero, one_mul] at hfz
      rw [hfa, hfz]
      refine (hlip a ha z hz haR hzR4 k).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have := mul_nonneg hK₀ hσ
      have := mul_nonneg hM0 hσ
      linarith
    · -- `|a - z| ≥ |z|/2`
      have hd : ‖z‖ ≤ 2 * ‖a - z‖ := by
        have := norm_sub_norm_le z a
        rw [norm_sub_rev] at this
        linarith
      have hak : |(S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) a k| ≤
          K₀ * σ * ‖a - z‖ := by
        rw [hfa]
        refine (hpt a ha haR k).trans ?_
        have : a k ≤ ‖a - z‖ := (hcoord a k).trans (by linarith)
        exact mul_le_mul_of_nonneg_left this (mul_nonneg hK₀ hσ)
      have hζ0 := hζ.nonneg (S.scale t • z)
      have hζ1 := hζ.le_one (S.scale t • z)
      have hzk : 0 < z k := by fin_cases k; exacts [hz.1, hz.2]
      have hz1 : |ζ (S.scale t • z) * S.velocityDifference P ψ t z k| ≤ K₀ * σ * z k := by
        by_cases hζz : ζ (S.scale t • z) = 0
        · rw [hζz, zero_mul, abs_zero]; positivity
        · have hzr : ‖S.scale t • z‖ < r := by
            by_contra hcon
            exact hζz (hζ.eq_zero _ (not_lt.1 hcon))
          have hzR4 : ‖z‖ < cutoffRadius (S.scale t) 4 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hzr
            rw [cutoffRadius, ← one_div, lt_div_iff₀ (by positivity)]
            nlinarith
          rw [abs_mul, abs_of_nonneg hζ0]
          calc ζ (S.scale t • z) * |S.velocityDifference P ψ t z k|
              ≤ 1 * |S.velocityDifference P ψ t z k| :=
                mul_le_mul_of_nonneg_right hζ1 (abs_nonneg _)
            _ ≤ K₀ * σ * z k := by rw [one_mul]; exact hpt z hz hzR4 k
      have hz2' : |(ζ (S.scale t • z) - 1) *
          (P.velocity z k + planarStreamVelocity ψ z k)| ≤ M * σ * z k := by
        rw [abs_mul, abs_of_nonpos (by linarith)]
        have := htail z hz hzν k
        have h1 : (-(ζ (S.scale t • z) - 1)) ≤ 1 := by linarith
        calc (-(ζ (S.scale t • z) - 1)) * |P.velocity z k + planarStreamVelocity ψ z k|
            ≤ 1 * |P.velocity z k + planarStreamVelocity ψ z k| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ ≤ M * ν ^ (-γ) * z k := by rw [one_mul]; exact this
          _ ≤ M * σ * z k := by gcongr
      have hzk' : z k ≤ 2 * ‖a - z‖ := (hcoord z k).trans hd
      have hzt : |(S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) z k| ≤
          (K₀ + M) * σ * (2 * ‖a - z‖) := by
        rw [hfz]
        calc _ ≤ |ζ (S.scale t • z) * S.velocityDifference P ψ t z k| +
              |(ζ (S.scale t • z) - 1) * (P.velocity z k + planarStreamVelocity ψ z k)| :=
              abs_add_le _ _
          _ ≤ K₀ * σ * z k + M * σ * z k := add_le_add hz1 hz2'
          _ = (K₀ + M) * σ * z k := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hzk' (mul_nonneg (add_nonneg hK₀ hM0) hσ)
      calc _ ≤ |(S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) a k| +
            |(S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) z k| := abs_sub _ _
        _ ≤ K₀ * σ * ‖a - z‖ + (K₀ + M) * σ * (2 * ‖a - z‖) := add_le_add hak hzt
        _ = (3 * K₀ + 2 * M) * σ * ‖a - z‖ := by ring
  -- the pair
  have he : ∀ k, |((S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.1 -
      (S.holderVelocity P ζ w t - P.modifiedVelocityField ψ) q.2) k| ≤
      (3 * K₀ + 2 * M) * σ * ‖q.1 - q.2‖ := fun k ↦ by
    rw [PiLp.sub_apply]
    by_cases h1 : ‖q.1‖ ≤ 2 * S.support t
    · have h2 : S.activeRadius B t < ‖q.2‖ := hact.resolve_left (by linarith)
      exact hkey q.1 hq.1 q.2 hq.2.1 h1 h2 k
    · have h1' : ‖q.2‖ ≤ 2 * S.support t := hS.resolve_left h1
      have h2 : S.activeRadius B t < ‖q.1‖ := hact.resolve_right (by linarith)
      rw [abs_sub_comm, norm_sub_rev]
      exact hkey q.2 hq.2.1 q.1 hq.1 h1' h2 k
  have hm := holderGapRateModulus_le_of_lipschitz j (sub_ne_zero.2 hq.2.2) he
  have hL := holderGapLipschitz_add_le j
  calc _ ≤ _ := hm
    _ ≤ 7 * ((3 * K₀ + 2 * M) * σ) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = 7 * (3 * K₀ + 2 * M) * σ := by ring

end Euler.BoundaryBlowup
