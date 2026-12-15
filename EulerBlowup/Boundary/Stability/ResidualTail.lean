/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ResidualTailTerms
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets
import BoussinesqBlowup.Boundary.Stream.ProfileStream

/-!
# The truncation tail of the wall-coordinate residual in the norms `Xᵢ`

## Motivation

The truncated profile does not solve the steady equations where the cutoff acts. How large is
the part of the residual that the truncation causes, in the norms of the energy, and does it
tend to zero as the truncation radius `ν` grows? (step 4 of the Euler outline, the truncation
of Part I (6.64) and the estimate (6.82); question `bb-euler`)

## The idea

The tail `T = F̄_M - F̄_2D` of the residual of the truncated profile (`residualTail`, Part I
(6.81)-(6.82)) vanishes on `|x| < ν`; this file proves `‖T‖_{Xᵢ} ≲ ν^{-1/6}`
(`exists_isComponentBounded_residualTail`): the vorticity component by point bounds, the axis and
the homogeneous Hölder criterion, the temperature components as a smooth part plus the
velocity-gradient part, whose axis factor `x₀^{1/2}` comes from the Hölder bound of the profile
Hessian.

The gain in `ν` comes from the support: a function with the point bounds
`(K ⟨x⟩^s, K ⟨x⟩^{s-1})` that vanishes on `|x| < ν` is at most `K ν^{s - 1/3}` times the
homogeneous bounds `min(|x|³, |x|^{1/3})` and `min(|x|², |x|^{-2/3})` of the Hölder criterion,
and at most `K ν^{s + eᵢ}` times the envelope of the sup weights.

## Main results

* `exists_isComponentBounded_residualTail`: there is `K` with `‖Tᵢ‖_{Xᵢ} ≤ K ν^{-1/6}` for every
  component and `ν ≥ 2` (all profiles with `P.Spec`, all truncation cutoffs).
* `exists_isComponentBounded_residualTail_omega`: `‖T_ω‖_{X₁} ≤ K ν^{s + 1/7}` with
  `s = max(ᾱ₁, -2/3) < -1/3` (the same scope).
* `isComponentBounded_of_pointBounds`, `isComponentBounded_two_of_pointBounds`: a function that
  vanishes on `|x| < ν` (and on the vertical axis for `i ≠ 2`), with the point bounds
  `(K ⟨x⟩^s, K ⟨x⟩^{s-1})`, is bounded in `Xᵢ` by `(24 + 36 Gᵢ) K ν^{s + eᵢ}`, and in `X₃` by
  `(1 + 36 G₃) K ν^{s + α_{g,n}}` (all such functions, `ν ≥ 2`). Their parts are
  `abs_le_componentEnvelope_of_pointBounds`, `abs_le_componentEnvelope_two_of_bound` and
  `rpow_bounds_of_pointBounds`.
* `temperatureTailSmooth`, `temperatureTailVelocity` (definitions): the smooth part
  `Sⱼ = (c̄_θ - c̄_l) ∂ⱼΔ₂ - Σₖ (c̄_l xₖ + ūₖ) ∂ⱼ∂ₖΔ₂` and the velocity-gradient part
  `Vⱼ = -Σₖ ∂ⱼūₖ ∂ₖΔ₂` of the temperature components, with
  `partialDeriv_temperatureResidualTail_eq_add`,
  `exists_hasPointBounds_temperatureTailSmooth`, `exists_abs_temperatureTailVelocity_holder`
  and `exists_abs_temperatureTailVelocity_le`.
* `exists_velocityGradient_bounds`: `|∂ⱼūₖ| ≤ C` and `|∂ⱼūₖ(x) - ∂ⱼūₖ(z)| ≤ L |x - z|^{1/2}` on
  the open upper half-plane (all profiles with `P.Spec`).
* `componentEnvelope_nonneg`, `componentEnvelope_eq_of_one_le`,
  `FrozenProfile.Spec.contDiffAt_streamFunction`, `FrozenProfile.Spec.contDiffAt_velocity_apply`:
  small facts used in other modules.

## Relations

The tail `residualTail` and its factors, with the tails `ω̄₀ - ω̄` and `Δ₂ = θ̄₀ - m_ν - θ̄` and
their bounds, are in `ResidualTailTerms.lean`. The envelope `componentEnvelope` and the
criterion `isComponentBounded_of_envelope` are in `ComponentBounds.lean`.

`exists_residualComparison` (`ResidualEstimate.lean`) uses
`exists_isComponentBounded_residualTail` for the tail of the residual comparison.
`CouplingTail.lean` and `CouplingTailHessian.lean` use the criteria from point bounds for the
tails of the coupling. `ResidualComparison.lean` uses `temperatureResidualTail_eq`.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constant `K` is not computed, and
the exponent `1/6` is what the decay `ᾱ₁ < -1/3` and the weights give; no sharper rate is
claimed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.64), (6.81), (6.82).
-/

@[expose] public noncomputable section

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv partialDeriv_add partialDeriv_const
  partialDeriv_mul partialDeriv_neg)

open PDE (partialDeriv_const_smul)

open PDE (partialDeriv_coord)

open EuclideanSpace (abs_apply_le_norm)
open Boussinesq (coordinateReflection_mem_upperHalfPlane)
open Real (rpow_le_rpow_of_nonpos)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open PDE (advectiveDerivative)
open scoped Topology ContDiff

set_option linter.missingDocs true

variable {χ : ℝ → ℝ} {ν : ℝ} {P : FrozenProfile}

/-! ### The tail in the norms of the components -/

/-- **The axis and radial envelope from point bounds on the open half-plane.** Let `g` vanish
on `|x| < ν` and on the vertical axis, with `|g| ≤ K ⟨x⟩^s` and `|Dg| ≤ K ⟨x⟩^{s-1}` on the open
half-plane, `-2/3 ≤ s`, `s + eᵢ ≤ 0`, `ν ≥ 2`, for a component `i ≠ 2`. Then on the quadrant
`|g| ≤ 4 K ν^{s + eᵢ} · componentEnvelope ν i`: the axis part by the mean value inequality from
the foot `(0, x₂)` (or directly where `x₁ ≥ |x|/2`), the radial part by `|x| ≥ ν`. -/
theorem abs_le_componentEnvelope_of_pointBounds {g : ℝ^2 → ℝ} {K s ν : ℝ} {i : Fin 3}
    (hi : i ≠ 2) (hK : 0 ≤ K) (hs : -(2 / 3) ≤ s) (hs' : s + envelopeExponent i ≤ 0) (hν : 2 ≤ ν)
    (hb : ∀ x ∈ upperHalfPlane, PDE.HasPointBounds g x (K * (1 + ‖x‖) ^ s)
      (K * (1 + ‖x‖) ^ (s - 1)))
    (hzero : ∀ x : ℝ^2, ‖x‖ < ν → g x = 0)
    (haxis : ∀ p : ℝ^2, p 0 = 0 → 0 < p 1 → g p = 0) {x : ℝ^2} (hx : x ∈ quadrant) :
    |g x| ≤ 4 * K * ν ^ (s + envelopeExponent i) * componentEnvelope ν i x := by
  set e := envelopeExponent i with he
  have he0 : 0 ≤ e := by
    rw [he]; fin_cases i <;> norm_num [envelopeExponent, growExponent]
  have hν0 : 0 < ν := by linarith
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  have hr0 : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ by rw [h] at hx0; simp at hx0
  have hA : 0 ≤ 4 * K * ν ^ (s + e) := by positivity
  have henv : 0 ≤ componentEnvelope ν i x := by
    simp only [componentEnvelope, show ¬(i = 2 ∧ ν / 2 ≤ ‖x‖) from fun h ↦ hi h.1, ite_false]
    exact le_min (mul_nonneg (Real.rpow_nonneg hx0.le _)
      (le_min (Real.rpow_nonneg hr0.le _) zero_le_one))
      (le_min (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hr0.le _))
  by_cases hin : ‖x‖ < ν
  · rw [hzero x hin, abs_zero]; positivity
  push Not at hin
  have h1 : 1 ≤ ‖x‖ := by linarith
  have henv' : componentEnvelope ν i x = min (x 0 ^ (1 / 2 : ℝ)) (‖x‖ ^ (-e)) := by
    simp only [componentEnvelope, show ¬(i = 2 ∧ ν / 2 ≤ ‖x‖) from fun h ↦ hi h.1, ite_false]
    have e1 : min (‖x‖ ^ (5 / 2 : ℝ)) 1 = 1 := min_eq_right (Real.one_le_rpow h1 (by norm_num))
    have e2 : min (‖x‖ ^ (1 / 4 : ℝ)) (‖x‖ ^ (-envelopeExponent i)) = ‖x‖ ^ (-e) := by
      rw [← he]
      exact min_eq_right (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    rw [e1, e2, mul_one]
  rw [henv', mul_min_of_nonneg _ _ hA]
  set t := 1 + ‖x‖ with ht
  have ht0 : 0 < t := by positivity
  have hxt : ‖x‖ ≤ t := by linarith
  have hgx : |g x| ≤ K * t ^ s := (hb x hx1).abs_le
  have hts : t ^ s ≤ ‖x‖ ^ s := Real.rpow_le_rpow_of_nonpos hr0 hxt (by linarith)
  have pw : ∀ a b : ℝ, ‖x‖ ^ a * ‖x‖ ^ b = ‖x‖ ^ (a + b) := fun a b ↦ (Real.rpow_add hr0 a b).symm
  have hνr : ν ^ (s - 1 / 2) ≤ ν ^ (s + e) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  refine le_min ?_ ?_
  · -- the axis part
    by_cases hfar : ‖x‖ ≤ 2 * x 0
    · have hsq : ‖x‖ ^ (1 / 2 : ℝ) ≤ 2 * x 0 ^ (1 / 2 : ℝ) := by
        calc ‖x‖ ^ (1 / 2 : ℝ) ≤ (2 * x 0) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hr0.le hfar (by norm_num)
          _ = 2 ^ (1 / 2 : ℝ) * x 0 ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hx0.le
          _ ≤ 2 * x 0 ^ (1 / 2 : ℝ) := by
              gcongr
              rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
      have hsplit : ‖x‖ ^ s = ‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (s - 1 / 2) := by
        rw [pw]; ring_nf
      have hν' : ‖x‖ ^ (s - 1 / 2) ≤ ν ^ (s - 1 / 2) := rpow_le_rpow_of_nonpos hν0 hin (by linarith)
      calc |g x| ≤ K * t ^ s := hgx
        _ ≤ K * ‖x‖ ^ s := by gcongr
        _ = K * (‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (s - 1 / 2)) := by rw [hsplit]
        _ ≤ K * (2 * x 0 ^ (1 / 2 : ℝ) * ν ^ (s + e)) := by
            gcongr
            exact hν'.trans hνr
        _ ≤ 4 * K * ν ^ (s + e) * x 0 ^ (1 / 2 : ℝ) := by
            have : 0 ≤ K * x 0 ^ (1 / 2 : ℝ) * ν ^ (s + e) := by positivity
            nlinarith
    · push Not at hfar
      set p : ℝ^2 := EuclideanSpace.single 1 (x 1) with hp
      have hp0 : p 0 = 0 := by simp [hp]
      have hp1 : p 1 = x 1 := by simp [hp]
      have hseg : ∀ w ∈ segment ℝ p x, w 1 = x 1 := by
        rintro w ⟨a, b, -, -, hab, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp1]
        rw [← add_mul, hab, one_mul]
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have hx1r : ‖x‖ / 2 ≤ x 1 := by nlinarith
      have hD : ∀ w ∈ segment ℝ p x, ‖fderiv ℝ g w‖ ≤ 4 * K * t ^ (s - 1) := by
        intro w hw
        have hwU : w ∈ upperHalfPlane := by
          change 0 < w 1; rw [hseg w hw]; exact hx1
        have hw1 : x 1 ≤ ‖w‖ := by
          rw [← hseg w hw]; exact (le_abs_self _).trans (abs_apply_le_norm w 1)
        have hle : t / 2 ≤ 1 + ‖w‖ := by rw [ht]; linarith
        have e1 : (1 + ‖w‖) ^ (s - 1) ≤ (t / 2) ^ (s - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
        have e2 : (t / 2) ^ (s - 1) = 2 ^ (1 - s) * t ^ (s - 1) := by
          rw [Real.div_rpow ht0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
          ring_nf
        have e3 : (2 : ℝ) ^ (1 - s) ≤ 4 := by
          calc (2 : ℝ) ^ (1 - s) ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := by norm_num
        calc ‖fderiv ℝ g w‖ ≤ K * (1 + ‖w‖) ^ (s - 1) := (hb w hwU).norm_fderiv_le
          _ ≤ K * (2 ^ (1 - s) * t ^ (s - 1)) := by rw [← e2]; gcongr
          _ ≤ K * (4 * t ^ (s - 1)) := by gcongr
          _ = 4 * K * t ^ (s - 1) := by ring
      have hfoot := abs_le_mul_abs_of_foot (fun w hw ↦ (hb w (by
        change 0 < w 1; rw [hseg w hw]; exact hx1)).differentiableAt)
        (haxis p hp0 (by rw [hp1]; exact hx1)) hD
      rw [abs_of_pos hx0] at hfoot
      have hx0s : x 0 ≤ x 0 ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
        have : x 0 = x 0 ^ (1 / 2 : ℝ) * x 0 ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hx0]; norm_num
        calc x 0 = x 0 ^ (1 / 2 : ℝ) * x 0 ^ (1 / 2 : ℝ) := this
          _ ≤ x 0 ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
              gcongr
              exact ((le_abs_self _).trans (abs_apply_le_norm x 0)).trans hxt
      have htt : t ^ (s - 1) * t ^ (1 / 2 : ℝ) = t ^ (s - 1 / 2) := by
        rw [← Real.rpow_add ht0]; ring_nf
      have hν' : t ^ (s - 1 / 2) ≤ ν ^ (s - 1 / 2) :=
        rpow_le_rpow_of_nonpos hν0 (by linarith) (by linarith)
      calc |g x| ≤ 4 * K * t ^ (s - 1) * x 0 := hfoot
        _ ≤ 4 * K * t ^ (s - 1) * (x 0 ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) := by gcongr
        _ = 4 * K * x 0 ^ (1 / 2 : ℝ) * (t ^ (s - 1) * t ^ (1 / 2 : ℝ)) := by ring
        _ = 4 * K * x 0 ^ (1 / 2 : ℝ) * t ^ (s - 1 / 2) := by rw [htt]
        _ ≤ 4 * K * x 0 ^ (1 / 2 : ℝ) * ν ^ (s + e) := by gcongr; exact hν'.trans hνr
        _ = 4 * K * ν ^ (s + e) * x 0 ^ (1 / 2 : ℝ) := by ring
  · -- the radial part
    have hsplit : ‖x‖ ^ s = ‖x‖ ^ (-e) * ‖x‖ ^ (s + e) := by
      rw [pw]; ring_nf
    have hν' : ‖x‖ ^ (s + e) ≤ ν ^ (s + e) := rpow_le_rpow_of_nonpos hν0 hin hs'
    calc |g x| ≤ K * t ^ s := hgx
      _ ≤ K * ‖x‖ ^ s := by gcongr
      _ = K * (‖x‖ ^ (-e) * ‖x‖ ^ (s + e)) := by rw [hsplit]
      _ ≤ K * (‖x‖ ^ (-e) * ν ^ (s + e)) := by gcongr
      _ ≤ 4 * K * ν ^ (s + e) * ‖x‖ ^ (-e) := by
          have : 0 ≤ K * ‖x‖ ^ (-e) * ν ^ (s + e) := by positivity
          nlinarith

/-- **The homogeneous bounds from point bounds**: a function vanishing near the points of
`|x| < ν`, `ν ≥ 1`, with `|g| ≤ K ⟨x⟩^s` and `|Dg| ≤ K ⟨x⟩^{s-1}` on the open half-plane,
`s ≤ 0`, satisfies on the quadrant `|g| ≤ A min(|x|³, |x|^{1/3})` and
`|Dg| ≤ A min(|x|², |x|^{-2/3})` with `A = K ν^{s - 1/3}`. -/
theorem rpow_bounds_of_pointBounds {g : ℝ^2 → ℝ} {K s ν : ℝ} (hK : 0 ≤ K) (hs : s ≤ 0)
    (hν : 1 ≤ ν)
    (hb : ∀ x ∈ upperHalfPlane, PDE.HasPointBounds g x (K * (1 + ‖x‖) ^ s)
      (K * (1 + ‖x‖) ^ (s - 1)))
    (hzero : ∀ x : ℝ^2, ‖x‖ < ν → g =ᶠ[𝓝 x] fun _ ↦ 0) :
    (∀ y ∈ quadrant, |g y| ≤ K * ν ^ (s - 1 / 3) * min (‖y‖ ^ (3 : ℝ)) (‖y‖ ^ (1 / 3 : ℝ))) ∧
      ∀ y ∈ quadrant, ‖fderiv ℝ g y‖ ≤
        K * ν ^ (s - 1 / 3) * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (-(2 / 3) : ℝ)) := by
  have hν0 : 0 < ν := by linarith
  have hA : 0 ≤ K * ν ^ (s - 1 / 3) := by positivity
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  -- the value: zero inside `|y| < ν`; beyond, `⟨y⟩^s ≤ |y|^{1/3} |y|^{s - 1/3}` and `|y| ≥ ν`
  · have hy0 : 0 < y 0 := hy.1
    have hr0 : 0 < ‖y‖ := norm_pos_iff.2 fun h ↦ by rw [h] at hy0; simp at hy0
    by_cases hin : ‖y‖ < ν
    · rw [(hzero y hin).self_of_nhds, abs_zero]; positivity
    push Not at hin
    have h1 : 1 ≤ ‖y‖ := hν.trans hin
    have e : min (‖y‖ ^ (3 : ℝ)) (‖y‖ ^ (1 / 3 : ℝ)) = ‖y‖ ^ (1 / 3 : ℝ) :=
      min_eq_right (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
    rw [e]
    have h2 : (1 + ‖y‖) ^ s ≤ ‖y‖ ^ s := Real.rpow_le_rpow_of_nonpos hr0 (by linarith) hs
    have h3 : ‖y‖ ^ s = ‖y‖ ^ (1 / 3 : ℝ) * ‖y‖ ^ (s - 1 / 3) := by
      rw [← Real.rpow_add hr0]; ring_nf
    have h4 : ‖y‖ ^ (s - 1 / 3) ≤ ν ^ (s - 1 / 3) :=
      Real.rpow_le_rpow_of_nonpos hν0 hin (by linarith)
    calc |g y| ≤ K * (1 + ‖y‖) ^ s := (hb y hy.2).abs_le
      _ ≤ K * ‖y‖ ^ s := by gcongr
      _ = K * (‖y‖ ^ (1 / 3 : ℝ) * ‖y‖ ^ (s - 1 / 3)) := by rw [h3]
      _ ≤ K * (‖y‖ ^ (1 / 3 : ℝ) * ν ^ (s - 1 / 3)) := by gcongr
      _ = K * ν ^ (s - 1 / 3) * ‖y‖ ^ (1 / 3 : ℝ) := by ring
  -- the gradient: the same with `⟨y⟩^{s-1} ≤ |y|^{-2/3} |y|^{s - 1/3}`
  · have hy0 : 0 < y 0 := hy.1
    have hr0 : 0 < ‖y‖ := norm_pos_iff.2 fun h ↦ by rw [h] at hy0; simp at hy0
    by_cases hin : ‖y‖ < ν
    · rw [(hzero y hin).fderiv_eq]; simp only [fderiv_fun_const, norm_zero]
      positivity
    push Not at hin
    have h1 : 1 ≤ ‖y‖ := hν.trans hin
    have e : min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (-(2 / 3) : ℝ)) = ‖y‖ ^ (-(2 / 3) : ℝ) :=
      min_eq_right (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
    rw [e]
    have h2 : (1 + ‖y‖) ^ (s - 1) ≤ ‖y‖ ^ (s - 1) :=
      Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
    have h3 : ‖y‖ ^ (s - 1) = ‖y‖ ^ (-(2 / 3) : ℝ) * ‖y‖ ^ (s - 1 / 3) := by
      rw [← Real.rpow_add hr0]; ring_nf
    have h4 : ‖y‖ ^ (s - 1 / 3) ≤ ν ^ (s - 1 / 3) :=
      Real.rpow_le_rpow_of_nonpos hν0 hin (by linarith)
    calc ‖fderiv ℝ g y‖ ≤ K * (1 + ‖y‖) ^ (s - 1) := (hb y hy.2).norm_fderiv_le
      _ ≤ K * ‖y‖ ^ (s - 1) := by gcongr
      _ = K * (‖y‖ ^ (-(2 / 3) : ℝ) * ‖y‖ ^ (s - 1 / 3)) := by rw [h3]
      _ ≤ K * (‖y‖ ^ (-(2 / 3) : ℝ) * ν ^ (s - 1 / 3)) := by gcongr
      _ = K * ν ^ (s - 1 / 3) * ‖y‖ ^ (-(2 / 3) : ℝ) := by ring

/-- **The tail component bound from point bounds**, for a component `i ≠ 2`: a function vanishing
near the points of `|x| < ν` and on the vertical axis, with the point bounds
`(K ⟨x⟩^s, K ⟨x⟩^{s-1})` on the open half-plane, `-2/3 ≤ s`, `s + eᵢ ≤ 0`, is bounded in `Xᵢ` by
`(24 + 36 Gᵢ) K ν^{s + eᵢ}` for `ν ≥ 2`. -/
theorem isComponentBounded_of_pointBounds {g : ℝ^2 → ℝ} {K s ν : ℝ} {i : Fin 3} (hi : i ≠ 2)
    (hK : 0 ≤ K) (hs : -(2 / 3) ≤ s) (hs' : s + envelopeExponent i ≤ 0) (hν : 2 ≤ ν)
    (hb : ∀ x ∈ upperHalfPlane, PDE.HasPointBounds g x (K * (1 + ‖x‖) ^ s)
      (K * (1 + ‖x‖) ^ (s - 1)))
    (hzero : ∀ x : ℝ^2, ‖x‖ < ν → g =ᶠ[𝓝 x] fun _ ↦ 0)
    (haxis : ∀ p : ℝ^2, p 0 = 0 → 0 < p 1 → g p = 0) :
    IsComponentBounded ν i g ((24 + 36 * holderGapBound i) * K * ν ^ (s + envelopeExponent i)) := by
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have he0 : 0 ≤ envelopeExponent i := by
    fin_cases i <;> norm_num [envelopeExponent, growExponent]
  have hs0 : s ≤ 0 := by linarith
  have henv := fun x (hx : x ∈ quadrant) ↦ abs_le_componentEnvelope_of_pointBounds hi hK hs hs'
    hν hb (fun x hx ↦ (hzero x hx).self_of_nhds) haxis hx
  obtain ⟨hv, hd⟩ := rpow_bounds_of_pointBounds hK hs0 hν1 hb hzero
  have hA : 0 ≤ K * ν ^ (s - 1 / 3) := by positivity
  have hhol := fun x (hx : x ∈ quadrant) z (hz : z ∈ quadrant) ↦
    abs_mul_holderWeight_sub_le_of_rpow_bounds i hA (fun y hy ↦ (hb y hy.2).differentiableAt)
      hv hd hx hz
  have h := isComponentBounded_of_envelope hν
    (by positivity : 0 ≤ 4 * K * ν ^ (s + envelopeExponent i))
    (by positivity : 0 ≤ 36 * (K * ν ^ (s - 1 / 3))) henv hhol
  refine h.mono ?_
  have hνs : ν ^ (s - 1 / 3) ≤ ν ^ (s + envelopeExponent i) :=
    Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
  have hG := holderGapBound_nonneg i
  have := mul_le_mul_of_nonneg_left hνs (mul_nonneg hG hK)
  nlinarith [mul_nonneg hG (mul_nonneg hK (Real.rpow_nonneg hν0.le (s + envelopeExponent i)))]

/-- **The vorticity component of the truncation tail in `X₁`**, Part I (6.82) for `i = 1`: for
`ν ≥ 2`, `‖T_ω‖_{X₁} ≤ K ν^{s + 1/7}` with `s = max(ᾱ₁, -2/3) < -1/3`. -/
theorem exists_isComponentBounded_residualTail_omega (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ν, 2 ≤ ν → IsComponentBounded ν 0 (residualTail P χ ν).omega
      (K * ν ^ (max P.farFieldExponent (-(2 / 3)) + 1 / 7)) := by
  obtain ⟨K₀, hK₀, hb⟩ := exists_hasPointBounds_residualTail_omega hP hχ
  refine ⟨(24 + 36 * holderGapBound 0) * K₀, by
    have := holderGapBound_nonneg 0; positivity, fun ν hν ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hα := hP.farFieldExponent_mem
  have hs' : max P.farFieldExponent (-(2 / 3)) + envelopeExponent 0 ≤ 0 := by
    rw [show envelopeExponent 0 = 1 / 7 from rfl]
    have : max P.farFieldExponent (-(2 / 3)) ≤ -(1 / 3) := max_le hα.2.le (by norm_num)
    linarith
  have h := isComponentBounded_of_pointBounds (i := 0) (by decide) hK₀ (le_max_right _ _) hs' hν
    (hb ν (by linarith)) (fun x hx ↦ residualTail_omega_eventuallyEq_zero hχ hν0 hx)
    (fun p hp0 hp1 ↦ residualTail_omega_axis hP hχ hν0 hp0 hp1)
  simpa [show envelopeExponent 0 = 1 / 7 from rfl] using h

/-! ### The temperature components of the tail -/

/-- The temperature part of the tail in coordinates. -/
theorem temperatureResidualTail_eq (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) :
    temperatureResidualTail P χ ν = fun x ↦
      -((P.spatialRate * x 0 + planarStreamVelocity P.streamFunction x 0) *
            (∂[0] (temperatureTail P χ ν)) x +
          (P.spatialRate * x 1 + planarStreamVelocity P.streamFunction x 1) *
            (∂[1] (temperatureTail P χ ν)) x) + P.temperatureRate * temperatureTail P χ ν x := by
  funext x
  simp only [temperatureResidualTail, advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- The profile stream is `C⁴` near the points of the open upper half-plane. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.contDiffAt_streamFunction
    (hP : P.Spec) {x : ℝ^2} (hx : x ∈ upperHalfPlane) : ContDiffAt ℝ 4 P.streamFunction x :=
  hP.streamFunction_regular.contDiffAt
    (Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx) fun y (hy : 0 < y 1) ↦ hy.le)

/-- The components of the profile velocity are `C³` near the points of the open upper
half-plane. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.contDiffAt_velocity_apply
    (hP : P.Spec) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (k : Fin 2) :
    ContDiffAt ℝ 3 (fun y ↦ planarStreamVelocity P.streamFunction y k) x := by
  have hψ := hP.contDiffAt_streamFunction hx
  fin_cases k
  · simp only [Fin.zero_eta, planarStreamVelocity_apply_zero]
    exact (hψ.partialDeriv 1 (by norm_num)).neg
  · simp only [Fin.mk_one, planarStreamVelocity_apply_one]
    exact hψ.partialDeriv 0 (by norm_num)

/-- **The derivatives of the temperature part of the tail**: on the open upper half-plane,
`∂ⱼF̄θ_T = Sⱼ - Σₖ ∂ⱼūₖ ∂ₖΔ₂` with the smooth part
`Sⱼ = (c̄_θ - c̄_l) ∂ⱼΔ₂ - Σₖ (c̄_l xₖ + ūₖ) ∂ⱼ∂ₖΔ₂`. -/
theorem partialDeriv_temperatureResidualTail (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) {y : ℝ^2} (hy : y ∈ upperHalfPlane) (j : Fin 2) :
    (∂[j] (temperatureResidualTail P χ ν)) y =
      ((P.temperatureRate - P.spatialRate) * (∂[j] (temperatureTail P χ ν)) y -
          ((P.spatialRate * y 0 + planarStreamVelocity P.streamFunction y 0) *
              (∂[j] (∂[0] (temperatureTail P χ ν))) y +
            (P.spatialRate * y 1 + planarStreamVelocity P.streamFunction y 1) *
              (∂[j] (∂[1] (temperatureTail P χ ν))) y)) -
        ((∂[j] fun z ↦ planarStreamVelocity P.streamFunction z 0) y *
            (∂[0] (temperatureTail P χ ν)) y +
          (∂[j] fun z ↦ planarStreamVelocity P.streamFunction z 1) y *
            (∂[1] (temperatureTail P χ ν)) y) := by
  obtain ⟨-, hc₂⟩ := contDiffAt_tails hP hχ hν hy
  have hb : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] (temperatureTail P χ ν)) y := fun k ↦
    (hc₂.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu : ∀ k : Fin 2, DifferentiableAt ℝ (fun z ↦ planarStreamVelocity P.streamFunction z k) y :=
    fun k ↦ (hP.contDiffAt_velocity_apply hy k).differentiableAt (by norm_num)
  have hl : ∀ k : Fin 2, DifferentiableAt ℝ (fun z : ℝ^2 ↦ P.spatialRate * z k) y := fun k ↦
    (differentiableAt_const _).mul (EuclideanSpace.proj k : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have ha : ∀ k : Fin 2, DifferentiableAt ℝ
      (fun z ↦ P.spatialRate * z k + planarStreamVelocity P.streamFunction z k) y := fun k ↦
    (hl k).add (hu k)
  have hpa : ∀ k : Fin 2,
      (∂[j] fun z ↦ P.spatialRate * z k + planarStreamVelocity P.streamFunction z k) y =
        P.spatialRate * (if j = k then 1 else 0) +
          (∂[j] fun z ↦ planarStreamVelocity P.streamFunction z k) y := by
    intro k
    rw [partialDeriv_add (hl k) (hu k)]
    congr 1
    have h := partialDeriv_const_smul (i := j) (x := y) P.spatialRate (f := fun z : ℝ^2 ↦ z k)
    simp only [smul_eq_mul] at h
    rw [h, partialDeriv_coord]
  have hΔ : DifferentiableAt ℝ (temperatureTail P χ ν) y := hc₂.differentiableAt (by norm_num)
  rw [temperatureResidualTail_eq]
  have hm : ∀ k : Fin 2, (∂[j] fun z ↦ (P.spatialRate * z k +
      planarStreamVelocity P.streamFunction z k) * (∂[k] (temperatureTail P χ ν)) z) y =
      (∂[j] fun z ↦ P.spatialRate * z k + planarStreamVelocity P.streamFunction z k) y *
          (∂[k] (temperatureTail P χ ν)) y +
        (P.spatialRate * y k + planarStreamVelocity P.streamFunction y k) *
          (∂[j] (∂[k] (temperatureTail P χ ν))) y := fun k ↦
    partialDeriv_mul (ha k) (hb k)
  have hp : ∀ k : Fin 2, DifferentiableAt ℝ (fun z ↦ (P.spatialRate * z k +
      planarStreamVelocity P.streamFunction z k) * (∂[k] (temperatureTail P χ ν)) z) y :=
    fun k ↦ (ha k).mul (hb k)
  have hsum : DifferentiableAt ℝ (fun z ↦ (P.spatialRate * z 0 +
      planarStreamVelocity P.streamFunction z 0) * (∂[0] (temperatureTail P χ ν)) z +
      (P.spatialRate * z 1 + planarStreamVelocity P.streamFunction z 1) *
        (∂[1] (temperatureTail P χ ν)) z) y :=
    (hp 0).add (hp 1)
  have hcΔ : DifferentiableAt ℝ (fun z ↦ P.temperatureRate * temperatureTail P χ ν z) y :=
    (differentiableAt_const _).mul hΔ
  have hneg : DifferentiableAt ℝ (fun z ↦ -((P.spatialRate * z 0 +
      planarStreamVelocity P.streamFunction z 0) * (∂[0] (temperatureTail P χ ν)) z +
      (P.spatialRate * z 1 + planarStreamVelocity P.streamFunction z 1) *
        (∂[1] (temperatureTail P χ ν)) z)) y := hsum.neg
  rw [partialDeriv_add hneg hcΔ]
  rw [show (fun z ↦ -((P.spatialRate * z 0 + planarStreamVelocity P.streamFunction z 0) *
      (∂[0] (temperatureTail P χ ν)) z + (P.spatialRate * z 1 +
        planarStreamVelocity P.streamFunction z 1) * (∂[1] (temperatureTail P χ ν)) z)) =
      -(fun z ↦ (P.spatialRate * z 0 + planarStreamVelocity P.streamFunction z 0) *
      (∂[0] (temperatureTail P χ ν)) z + (P.spatialRate * z 1 +
        planarStreamVelocity P.streamFunction z 1) * (∂[1] (temperatureTail P χ ν)) z) from rfl,
    partialDeriv_neg, partialDeriv_add (hp 0) (hp 1), hm 0, hm 1, hpa 0, hpa 1]
  have hc := partialDeriv_const_smul (i := j) (x := y) P.temperatureRate
    (f := temperatureTail P χ ν)
  simp only [smul_eq_mul] at hc
  rw [hc]
  fin_cases j <;> simp <;> ring

/-- **The axis values of the tail and of the profile stream**: on the vertical axis of the open
half-plane `∂ₓΔ₂ = ∂ₓ∂ᵧΔ₂ = 0` (`Δ₂` even), `ū₀ = -∂ᵧψ̄ = 0` and `∂ₓ²ψ̄ = 0` (`ψ̄` odd). -/
theorem tail_axis_values (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {p : ℝ^2}
    (hp0 : p 0 = 0) (hp1 : 0 < p 1) :
    (∂[0] (temperatureTail P χ ν)) p = 0 ∧ (∂[0] (∂[1] (temperatureTail P χ ν))) p = 0 ∧
      planarStreamVelocity P.streamFunction p 0 = 0 ∧
      (∂[0] (∂[0] P.streamFunction)) p = 0 := by
  have hp : p ∈ upperHalfPlane := hp1
  have hU := isOpen_upperHalfPlane
  have hσ : ∀ y ∈ upperHalfPlane, PDE.Common.coordinateReflection 0 y ∈ upperHalfPlane :=
    fun y hy ↦ coordinateReflection_mem_upperHalfPlane hy
  have hd₂ : ∀ k : ℕ, k ≤ 3 → ∀ y ∈ upperHalfPlane, ContDiffAt ℝ k (temperatureTail P χ ν) y :=
    fun k hk y hy ↦ (contDiffAt_tails hP hχ hν hy).2.of_le (by exact_mod_cast (hk.trans
      (by norm_num : 3 ≤ 4)))
  have hdψ : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 4 P.streamFunction y := fun y hy ↦
    hP.contDiffAt_streamFunction hy
  have hpar : PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 1 (temperatureTail P χ ν) :=
    fun y hy ↦ by rw [one_mul]; exact isTangentiallyEven_temperatureTail hP y (le_of_lt hy)
  have hDΔ : DifferentiableOn ℝ (temperatureTail P χ ν) upperHalfPlane := fun y hy ↦
    ((hd₂ 1 (by norm_num) y hy).differentiableAt (by norm_num)).differentiableWithinAt
  have hDΔ₁ : DifferentiableOn ℝ (∂[1] (temperatureTail P χ ν)) upperHalfPlane := fun y hy ↦
    (((hd₂ 2 (by norm_num) y hy).partialDeriv 1 (k := 1) (by norm_num)).differentiableAt
      (by norm_num)).differentiableWithinAt
  have h0 := (hpar.partialDeriv_same hU hσ hDΔ).eq_zero_of_apply_eq_zero hp hp0
  have h1 := ((hpar.partialDeriv_of_ne hU hσ hDΔ (j := 1) (by decide)).partialDeriv_same hU hσ
    hDΔ₁).eq_zero_of_apply_eq_zero hp hp0
  have hparψ : PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) P.streamFunction :=
    fun y hy ↦ by rw [neg_one_mul]; exact hP.stream.odd y (le_of_lt hy)
  have hDψ : DifferentiableOn ℝ P.streamFunction upperHalfPlane := fun y hy ↦
    ((hdψ y hy).differentiableAt (by norm_num)).differentiableWithinAt
  have hDψ₀ : DifferentiableOn ℝ (∂[0] P.streamFunction) upperHalfPlane := fun y hy ↦
    (((hdψ y hy).partialDeriv 0 (k := 1) (by norm_num)).differentiableAt
      (by norm_num)).differentiableWithinAt
  have h2 := (hparψ.partialDeriv_of_ne hU hσ hDψ (j := 1) (by decide)).eq_zero_of_apply_eq_zero
    hp hp0
  have h3' : PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 (-1)
      (∂[0] (∂[0] P.streamFunction)) := by
    simpa using (hparψ.partialDeriv_same hU hσ hDψ).partialDeriv_same hU hσ hDψ₀
  refine ⟨h0, h1, ?_, h3'.eq_zero_of_apply_eq_zero hp hp0⟩
  rw [planarStreamVelocity_apply_zero, h2, neg_zero]

/-- **The envelope of `ξ` from point bounds**: a function vanishing on `|x| < ν`, with
`|g| ≤ K ⟨x⟩^s` on the open half-plane and `s + α_{g,n} ≤ 0`, `ν ≥ 2`, satisfies
`|g| ≤ K ν^{s + α_{g,n}} · componentEnvelope ν 2` on the quadrant (beyond `ν/2` the modified
weights of `ξ` are not singular at the axis). -/
theorem abs_le_componentEnvelope_two_of_bound {g : ℝ^2 → ℝ} {K s ν : ℝ} (hK : 0 ≤ K)
    (hs' : s + growExponent ≤ 0) (hν : 2 ≤ ν)
    (hb : ∀ x ∈ upperHalfPlane, |g x| ≤ K * (1 + ‖x‖) ^ s)
    (hzero : ∀ x : ℝ^2, ‖x‖ < ν → g x = 0) {x : ℝ^2} (hx : x ∈ quadrant) :
    |g x| ≤ K * ν ^ (s + growExponent) * componentEnvelope ν 2 x := by
  have hν0 : 0 < ν := by linarith
  have hx0 : 0 < x 0 := hx.1
  have hr0 : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ by rw [h] at hx0; simp at hx0
  by_cases hin : ‖x‖ < ν
  · rw [hzero x hin, abs_zero]
    have henv : 0 ≤ componentEnvelope ν 2 x := by
      unfold componentEnvelope
      split_ifs
      · exact Real.rpow_nonneg hr0.le _
      · exact le_min (mul_nonneg (Real.rpow_nonneg hx0.le _)
          (le_min (Real.rpow_nonneg hr0.le _) zero_le_one))
          (le_min (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hr0.le _))
    positivity
  push Not at hin
  have henv : componentEnvelope ν 2 x = ‖x‖ ^ (-(growExponent : ℝ)) := by
    simp only [componentEnvelope, show ν / 2 ≤ ‖x‖ by linarith, and_self, ite_true]
  rw [henv]
  have h1 : (1 + ‖x‖) ^ s ≤ ‖x‖ ^ s :=
    Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by norm_num [growExponent] at hs' ⊢; linarith)
  have hsplit : ‖x‖ ^ s = ‖x‖ ^ (-(growExponent : ℝ)) * ‖x‖ ^ (s + growExponent) := by
    rw [← Real.rpow_add hr0]; ring_nf
  have hν' : ‖x‖ ^ (s + growExponent) ≤ ν ^ (s + growExponent) :=
    Real.rpow_le_rpow_of_nonpos hν0 hin hs'
  calc |g x| ≤ K * (1 + ‖x‖) ^ s := hb x hx.2
    _ ≤ K * ‖x‖ ^ s := by gcongr
    _ = K * (‖x‖ ^ (-(growExponent : ℝ)) * ‖x‖ ^ (s + growExponent)) := by rw [hsplit]
    _ ≤ K * (‖x‖ ^ (-(growExponent : ℝ)) * ν ^ (s + growExponent)) := by gcongr
    _ = K * ν ^ (s + growExponent) * ‖x‖ ^ (-(growExponent : ℝ)) := by ring

/-- **The tail component bound of `ξ` from point bounds**: a function vanishing near the points
of `|x| < ν`, with the point bounds `(K ⟨x⟩^s, K ⟨x⟩^{s-1})`, `s + α_{g,n} ≤ 0`, is
bounded in `X₃` by `(1 + 36 G₃) K ν^{s + α_{g,n}}` for `ν ≥ 2`. -/
theorem isComponentBounded_two_of_pointBounds {g : ℝ^2 → ℝ} {K s ν : ℝ} (hK : 0 ≤ K)
    (hs' : s + growExponent ≤ 0) (hν : 2 ≤ ν)
    (hb : ∀ x ∈ upperHalfPlane, PDE.HasPointBounds g x (K * (1 + ‖x‖) ^ s)
      (K * (1 + ‖x‖) ^ (s - 1)))
    (hzero : ∀ x : ℝ^2, ‖x‖ < ν → g =ᶠ[𝓝 x] fun _ ↦ 0) :
    IsComponentBounded ν 2 g ((6 + 36 * holderGapBound 2) * K * ν ^ (s + growExponent)) := by
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hg0 : (0 : ℝ) ≤ growExponent := by norm_num [growExponent]
  have hs0 : s ≤ 0 := by linarith
  have henv := fun x (hx : x ∈ quadrant) ↦ abs_le_componentEnvelope_two_of_bound hK hs' hν
    (fun y hy ↦ (hb y hy).abs_le) (fun y hy ↦ (hzero y hy).self_of_nhds) hx
  obtain ⟨hv, hd⟩ := rpow_bounds_of_pointBounds hK hs0 hν1 hb hzero
  have hA : 0 ≤ K * ν ^ (s - 1 / 3) := by positivity
  have hhol := fun x (hx : x ∈ quadrant) z (hz : z ∈ quadrant) ↦
    abs_mul_holderWeight_sub_le_of_rpow_bounds 2 hA (fun y hy ↦ (hb y hy.2).differentiableAt)
      hv hd hx hz
  have h := isComponentBounded_of_envelope hν (by positivity : 0 ≤ K * ν ^ (s + growExponent))
    (by positivity : 0 ≤ 36 * (K * ν ^ (s - 1 / 3))) henv hhol
  refine h.mono ?_
  have hνs : ν ^ (s - 1 / 3) ≤ ν ^ (s + growExponent) :=
    Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
  have hG := holderGapBound_nonneg 2
  have := mul_le_mul_of_nonneg_left hνs (mul_nonneg hG hK)
  nlinarith [mul_nonneg hG (mul_nonneg hK (Real.rpow_nonneg hν0.le (s + growExponent)))]

/-- The smooth part `Sⱼ = (c̄_θ - c̄_l) ∂ⱼΔ₂ - Σₖ (c̄_l xₖ + ūₖ) ∂ⱼ∂ₖΔ₂` of the temperature
components of the tail. -/
def temperatureTailSmooth (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) (j : Fin 2) (y : ℝ^2) : ℝ :=
  (P.temperatureRate - P.spatialRate) * (∂[j] (temperatureTail P χ ν)) y -
    ((P.spatialRate * y 0 + planarStreamVelocity P.streamFunction y 0) *
        (∂[j] (∂[0] (temperatureTail P χ ν))) y +
      (P.spatialRate * y 1 + planarStreamVelocity P.streamFunction y 1) *
        (∂[j] (∂[1] (temperatureTail P χ ν))) y)

/-- **Point bounds of the smooth part** of the temperature components of the tail:
`(K ⟨x⟩^{-2/3}, K ⟨x⟩^{-5/3})` on the open upper half-plane for `ν ≥ 1`. -/
theorem exists_hasPointBounds_temperatureTailSmooth (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ν, 1 ≤ ν → ∀ x ∈ upperHalfPlane, ∀ j : Fin 2,
      PDE.HasPointBounds (temperatureTailSmooth P χ ν j) x (K * (1 + ‖x‖) ^ (-(2 / 3) : ℝ))
        (K * (1 + ‖x‖) ^ ((-(2 / 3) : ℝ) - 1)) := by
  obtain ⟨C, hC0, hC⟩ := exists_hasPointBounds_tails hP hχ
  obtain ⟨Cv, hCv0, hCv⟩ := exists_hasPointBounds_velocity hP hχ
  set V := |P.spatialRate| + Cv with hV
  set V' := |P.spatialRate| + 2 * Cv with hV'
  set c := P.temperatureRate - P.spatialRate with hc
  set K := |c| * C + 2 * (V * C + C * V') + 2 * (V * C) with hK
  refine ⟨K, by positivity, fun ν hν x hx j ↦ ?_⟩
  obtain ⟨-, -, b₂, b₃⟩ := hC ν hν x hx
  set t := 1 + ‖x‖ with ht
  have ht0 : 0 < t := by positivity
  have tmul : ∀ e : ℝ, t * t ^ (e - 1) = t ^ e := fun e ↦ by
    have h := Real.rpow_add ht0 1 (e - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (e - 1) = e by ring] at h
    exact h.symm
  have ha : ∀ i : Fin 2, PDE.HasPointBounds
      (fun y ↦ P.spatialRate * y i + planarStreamVelocity P.streamFunction y i) x (V * t) V' := by
    intro i
    refine (((hasPointBounds_coord i x).const_mul P.spatialRate).add (hCv x hx i)).mono ?_ ?_
    · have hxi : |x i| ≤ t := (abs_apply_le_norm x i).trans (by linarith)
      have := mul_le_mul_of_nonneg_left hxi (abs_nonneg P.spatialRate)
      rw [hV]; nlinarith
    · rw [hV']; linarith
  have hp : ∀ i : Fin 2, PDE.HasPointBounds
      (fun y ↦ (P.spatialRate * y i + planarStreamVelocity P.streamFunction y i) *
        (∂[j] (∂[i] (temperatureTail P χ ν))) y) x (V * C * t ^ (-(2 / 3) : ℝ))
        ((V * C + C * V') * t ^ (-(5 / 3) : ℝ)) := by
    intro i
    refine ((ha i).mul (b₃ i j)).mono (le_of_eq ?_) (le_of_eq ?_)
    · have := tmul (-(2 / 3)); rw [show (-(2 / 3) : ℝ) - 1 = -(5 / 3) by norm_num] at this
      calc V * t * (C * t ^ (-(5 / 3) : ℝ)) = V * C * (t * t ^ (-(5 / 3) : ℝ)) := by ring
        _ = V * C * t ^ (-(2 / 3) : ℝ) := by rw [this]
    · have := tmul (-(5 / 3)); rw [show (-(5 / 3) : ℝ) - 1 = -(8 / 3) by norm_num] at this
      calc V * t * (C * t ^ (-(8 / 3) : ℝ)) + C * t ^ (-(5 / 3) : ℝ) * V' =
            V * C * (t * t ^ (-(8 / 3) : ℝ)) + C * V' * t ^ (-(5 / 3) : ℝ) := by ring
        _ = (V * C + C * V') * t ^ (-(5 / 3) : ℝ) := by rw [this]; ring
  have h := ((b₂ j).const_mul c).sub ((hp 0).add (hp 1))
  refine h.mono ?_ ?_
  · have hp0 : 0 ≤ t ^ (-(2 / 3) : ℝ) := by positivity
    calc |c| * (C * t ^ (-(2 / 3) : ℝ)) + (V * C * t ^ (-(2 / 3) : ℝ) +
          V * C * t ^ (-(2 / 3) : ℝ)) = (|c| * C + 2 * (V * C)) * t ^ (-(2 / 3) : ℝ) := by ring
      _ ≤ K * t ^ (-(2 / 3) : ℝ) := by
          gcongr; rw [hK]; have : 0 ≤ 2 * (V * C + C * V') := by positivity
          linarith
  · have hp0 : 0 ≤ t ^ (-(5 / 3) : ℝ) := by positivity
    rw [show (-(2 / 3) : ℝ) - 1 = -(5 / 3) by norm_num]
    calc |c| * (C * t ^ (-(5 / 3) : ℝ)) + ((V * C + C * V') * t ^ (-(5 / 3) : ℝ) +
          (V * C + C * V') * t ^ (-(5 / 3) : ℝ)) =
          (|c| * C + 2 * (V * C + C * V')) * t ^ (-(5 / 3) : ℝ) := by ring
      _ ≤ K * t ^ (-(5 / 3) : ℝ) := by
          gcongr; rw [hK]; have : 0 ≤ 2 * (V * C) := by positivity
          linarith

/-- The smooth part vanishes near the points of `|x| < ν`. -/
theorem temperatureTailSmooth_eventuallyEq_zero (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    {x : ℝ^2} (hx : ‖x‖ < ν) (j : Fin 2) :
    temperatureTailSmooth P χ ν j =ᶠ[𝓝 x] fun _ ↦ 0 := by
  obtain ⟨-, h₂⟩ := vorticityTail_eventuallyEq_zero (P := P) hχ hν hx
  have hz : ∀ i : Fin 2, (∂[i] fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 := fun i ↦ by
    funext y; exact partialDeriv_const (i := i) (x := y) (0 : ℝ)
  have d₁ : ∀ i : Fin 2, ∂[i] (temperatureTail P χ ν) =ᶠ[𝓝 x] fun _ ↦ 0 := fun i ↦ by
    simpa [hz i] using h₂.partialDeriv i
  have d₂ : ∀ i k : Fin 2, ∂[k] (∂[i] (temperatureTail P χ ν)) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    fun i k ↦ by simpa [hz k] using (d₁ i).partialDeriv k
  filter_upwards [d₁ j, d₂ 0 j, d₂ 1 j] with y e e0 e1
  simp [temperatureTailSmooth, e, e0, e1]

/-- The smooth part of the `η` component vanishes on the vertical axis. -/
theorem temperatureTailSmooth_zero_axis (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    {p : ℝ^2} (hp0 : p 0 = 0) (hp1 : 0 < p 1) : temperatureTailSmooth P χ ν 0 p = 0 := by
  obtain ⟨h0, h1, hu, -⟩ := tail_axis_values hP hχ hν hp0 hp1
  simp only [temperatureTailSmooth, h0, h1, hu, hp0]
  ring

/-! ### The velocity-gradient part of the temperature components -/

/-- **The bounds of the profile velocity gradient**: on the open upper half-plane
`|∂ⱼūₖ| ≤ C` and `|∂ⱼūₖ(x) - ∂ⱼūₖ(z)| ≤ L |x - z|^{1/2}`. -/
theorem exists_velocityGradient_bounds (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ C L, 0 ≤ C ∧ 0 ≤ L ∧ ∀ j k : Fin 2,
      (∀ x ∈ upperHalfPlane, |(∂[j] fun z ↦ planarStreamVelocity P.streamFunction z k) x| ≤ C) ∧
      ∀ x ∈ upperHalfPlane, ∀ z ∈ upperHalfPlane,
        |(∂[j] fun y ↦ planarStreamVelocity P.streamFunction y k) x -
            (∂[j] fun y ↦ planarStreamVelocity P.streamFunction y k) z| ≤
          L * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := hP.exists_streamFunction_decay hχ
  obtain ⟨L, hL0, hL⟩ := hP.exists_streamFunction_hessian_holder
  refine ⟨C, L, hC0, hL0, fun j k ↦ ?_⟩
  have e0 : (∂[j] fun z ↦ planarStreamVelocity P.streamFunction z 0) =
      fun z ↦ -(∂[j] (∂[1] P.streamFunction)) z := by
    funext z
    simp only [planarStreamVelocity_apply_zero]
    exact partialDeriv_neg (f := ∂[1] P.streamFunction)
  have e1 : (∂[j] fun z ↦ planarStreamVelocity P.streamFunction z 1) =
      ∂[j] (∂[0] P.streamFunction) := by
    funext z; simp only [planarStreamVelocity_apply_one]
  have hρ : ∀ x : ℝ^2, C * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ C := fun x ↦
    mul_le_of_le_one_right hC0
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num))
  fin_cases k
  · simp only [Fin.zero_eta, e0]
    refine ⟨fun x hx ↦ ?_, fun x hx z hz ↦ ?_⟩
    · rw [abs_neg]
      exact ((hC x hx).1 1 j).trans (hρ x)
    · rw [show -(∂[j] (∂[1] P.streamFunction)) x - -(∂[j] (∂[1] P.streamFunction)) z =
        -((∂[j] (∂[1] P.streamFunction)) x - (∂[j] (∂[1] P.streamFunction)) z) by ring, abs_neg]
      exact hL x z hx hz 1 j
  · simp only [Fin.mk_one, e1]
    refine ⟨fun x hx ↦ ?_, fun x hx z hz ↦ hL x z hx hz 0 j⟩
    exact ((hC x hx).1 0 j).trans (hρ x)

/-- The velocity-gradient part `Vⱼ = -Σₖ ∂ⱼūₖ ∂ₖΔ₂` of the temperature components of the
tail. -/
def temperatureTailVelocity (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) (j : Fin 2) (y : ℝ^2) : ℝ :=
  -((∂[j] fun z ↦ planarStreamVelocity P.streamFunction z 0) y *
        (∂[0] (temperatureTail P χ ν)) y +
      (∂[j] fun z ↦ planarStreamVelocity P.streamFunction z 1) y *
        (∂[1] (temperatureTail P χ ν)) y)

/-- **The two-point bound of the velocity-gradient part**: for `ν ≥ 2`, on the quadrant,
`|Vⱼ ψᵢ (x) - Vⱼ ψᵢ (z)| ≤ L ν^{-1/2} |x - z|^{1/2}`: the gradient `∂ⱼūₖ` is bounded and
`1/2`-Hölder, and `∂ₖΔ₂ ψᵢ` is `O(ν^{-1/2})` and `1/2`-Hölder with constant `O(ν^{-1})`. -/
theorem exists_abs_temperatureTailVelocity_holder (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ L, 0 ≤ L ∧ ∀ ν, 2 ≤ ν → ∀ (i : Fin 3) (j : Fin 2), ∀ x ∈ quadrant, ∀ z ∈ quadrant,
      |temperatureTailVelocity P χ ν j x * holderWeight i x -
          temperatureTailVelocity P χ ν j z * holderWeight i z| ≤
        L * ν ^ (-(1 / 2) : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨Cu, Lu, hCu, hLu, hU⟩ := exists_velocityGradient_bounds hP hχ
  obtain ⟨C, hC0, hC⟩ := exists_hasPointBounds_tails hP hχ
  refine ⟨2 * (Lu * (6 * C) + Cu * (36 * C)), by positivity, fun ν hν i j x hx z hz ↦ ?_⟩
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  -- the factor `bₖ = ∂ₖΔ₂ ψᵢ`
  have hbp : ∀ k : Fin 2, ∀ y ∈ upperHalfPlane, PDE.HasPointBounds (∂[k] (temperatureTail P χ ν))
      y (C * (1 + ‖y‖) ^ (-(2 / 3) : ℝ)) (C * (1 + ‖y‖) ^ ((-(2 / 3) : ℝ) - 1)) := by
    intro k y hy
    have h := (hC ν hν1 y hy).2.2.1 k
    rwa [show (-(2 / 3) : ℝ) - 1 = -(5 / 3) by norm_num]
  have hbz : ∀ k : Fin 2, ∀ y : ℝ^2, ‖y‖ < ν →
      ∂[k] (temperatureTail P χ ν) =ᶠ[𝓝 y] fun _ ↦ 0 := by
    intro k y hy
    obtain ⟨-, h₂⟩ := vorticityTail_eventuallyEq_zero (P := P) hχ hν0 hy
    have hz : (∂[k] fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      funext w; exact partialDeriv_const (i := k) (x := w) (0 : ℝ)
    simpa [hz] using h₂.partialDeriv k
  have hbh : ∀ k : Fin 2, |(∂[k] (temperatureTail P χ ν)) x * holderWeight i x -
      (∂[k] (temperatureTail P χ ν)) z * holderWeight i z| ≤
        36 * (C * ν ^ ((-(2 / 3) : ℝ) - 1 / 3)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    intro k
    obtain ⟨hv, hd⟩ := rpow_bounds_of_pointBounds hC0 (by norm_num) hν1 (hbp k) (hbz k)
    exact abs_mul_holderWeight_sub_le_of_rpow_bounds i (by positivity)
      (fun y hy ↦ (hbp k y hy.2).differentiableAt) hv hd hx hz
  have hbs : ∀ k : Fin 2, ∀ y ∈ quadrant,
      |(∂[k] (temperatureTail P χ ν)) y * holderWeight i y| ≤ 6 * C * ν ^ (-(1 / 2) : ℝ) := by
    intro k y hy
    have hy0 : 0 < y 0 := hy.1
    have hne : y ≠ 0 := fun h ↦ by rw [h] at hy0; simp at hy0
    have hr0 : 0 < ‖y‖ := norm_pos_iff.2 hne
    by_cases hin : ‖y‖ < ν
    · rw [(hbz k y hin).self_of_nhds, zero_mul, abs_zero]; positivity
    push Not at hin
    have h1 : 1 ≤ ‖y‖ := hν1.trans hin
    obtain ⟨-, hψ, -⟩ := holderWeight_bounds i hne
    have hψ0 : 0 ≤ holderWeight i y := (holderWeight_pos i hne).le
    have e1 : ‖y‖ ^ (-(5 / 2) : ℝ) ≤ ‖y‖ ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have e2 : (1 + ‖y‖) ^ (-(2 / 3) : ℝ) ≤ ‖y‖ ^ (-(2 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by norm_num)
    have e3 : ‖y‖ ^ (-(2 / 3) : ℝ) * ‖y‖ ^ (1 / 6 : ℝ) = ‖y‖ ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_add hr0]; norm_num
    have e4 : ‖y‖ ^ (-(1 / 2) : ℝ) ≤ ν ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hν0 hin (by norm_num)
    rw [abs_mul, abs_of_nonneg hψ0]
    calc |(∂[k] (temperatureTail P χ ν)) y| * holderWeight i y ≤
          (C * (1 + ‖y‖) ^ (-(2 / 3) : ℝ)) * (3 * (‖y‖ ^ (-(5 / 2) : ℝ) + ‖y‖ ^ (1 / 6 : ℝ))) :=
          mul_le_mul (hbp k y hy.2).abs_le hψ hψ0 (by positivity)
      _ ≤ (C * ‖y‖ ^ (-(2 / 3) : ℝ)) * (3 * (‖y‖ ^ (1 / 6 : ℝ) + ‖y‖ ^ (1 / 6 : ℝ))) := by
          gcongr
      _ = 6 * C * (‖y‖ ^ (-(2 / 3) : ℝ) * ‖y‖ ^ (1 / 6 : ℝ)) := by ring
      _ = 6 * C * ‖y‖ ^ (-(1 / 2) : ℝ) := by rw [e3]
      _ ≤ 6 * C * ν ^ (-(1 / 2) : ℝ) := by gcongr
  -- the product estimate for each `k`
  have hk : ∀ k : Fin 2,
      |(∂[j] fun y ↦ planarStreamVelocity P.streamFunction y k) x *
            ((∂[k] (temperatureTail P χ ν)) x * holderWeight i x) -
          (∂[j] fun y ↦ planarStreamVelocity P.streamFunction y k) z *
            ((∂[k] (temperatureTail P χ ν)) z * holderWeight i z)| ≤
        (Lu * (6 * C) + Cu * (36 * C)) * ν ^ (-(1 / 2) : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    intro k
    obtain ⟨hbd, hhol⟩ := hU j k
    have hpow : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hν' : ν ^ ((-(2 / 3) : ℝ) - 1 / 3) ≤ ν ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
    refine (HolderSpace.abs_mul_sub_mul_le_add _ _ _ _).trans ?_
    have t1 := mul_le_mul (hhol x hx.2 z hz.2) (hbs k z hz) (abs_nonneg _) (by positivity)
    have t2 := mul_le_mul (hbd x hx.2) ((hbh k).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hν' hC0) (by norm_num)) hpow))
      (abs_nonneg _) hCu
    calc _ ≤ Lu * ‖x - z‖ ^ (1 / 2 : ℝ) * (6 * C * ν ^ (-(1 / 2) : ℝ)) +
          Cu * (36 * (C * ν ^ (-(1 / 2) : ℝ)) * ‖x - z‖ ^ (1 / 2 : ℝ)) := add_le_add t1 t2
      _ = _ := by ring
  have e : temperatureTailVelocity P χ ν j x * holderWeight i x -
      temperatureTailVelocity P χ ν j z * holderWeight i z =
      -(((∂[j] fun y ↦ planarStreamVelocity P.streamFunction y 0) x *
            ((∂[0] (temperatureTail P χ ν)) x * holderWeight i x) -
          (∂[j] fun y ↦ planarStreamVelocity P.streamFunction y 0) z *
            ((∂[0] (temperatureTail P χ ν)) z * holderWeight i z)) +
        ((∂[j] fun y ↦ planarStreamVelocity P.streamFunction y 1) x *
            ((∂[1] (temperatureTail P χ ν)) x * holderWeight i x) -
          (∂[j] fun y ↦ planarStreamVelocity P.streamFunction y 1) z *
            ((∂[1] (temperatureTail P χ ν)) z * holderWeight i z))) := by
    simp only [temperatureTailVelocity]; ring
  rw [e, abs_neg]
  refine (abs_add_le _ _).trans ?_
  have := add_le_add (hk 0) (hk 1)
  linarith

/-- The envelope beyond the unit disc for a component `i ≠ 2`:
`componentEnvelope ν i x = min(x₀^{1/2}, |x|^{-eᵢ})`. -/
theorem componentEnvelope_eq_of_one_le {ν : ℝ} {i : Fin 3} (hi : i ≠ 2) {x : ℝ^2}
    (h1 : 1 ≤ ‖x‖) :
    componentEnvelope ν i x = min (x 0 ^ (1 / 2 : ℝ)) (‖x‖ ^ (-envelopeExponent i)) := by
  have he0 : 0 ≤ envelopeExponent i := by
    fin_cases i <;> norm_num [envelopeExponent, growExponent]
  simp only [componentEnvelope, show ¬(i = 2 ∧ ν / 2 ≤ ‖x‖) from fun h ↦ hi h.1, ite_false]
  have e1 : min (‖x‖ ^ (5 / 2 : ℝ)) 1 = 1 := min_eq_right (Real.one_le_rpow h1 (by norm_num))
  have e2 : min (‖x‖ ^ (1 / 4 : ℝ)) (‖x‖ ^ (-envelopeExponent i)) =
      ‖x‖ ^ (-envelopeExponent i) :=
    min_eq_right (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  rw [e1, e2, mul_one]

/-- The envelope is nonnegative on the quadrant. -/
theorem componentEnvelope_nonneg (ν : ℝ) (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    0 ≤ componentEnvelope ν i x := by
  have hx0 : 0 < x 0 := hx.1
  have hr0 : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ by rw [h] at hx0; simp at hx0
  unfold componentEnvelope
  split_ifs
  · exact Real.rpow_nonneg hr0.le _
  · exact le_min (mul_nonneg (Real.rpow_nonneg hx0.le _)
      (le_min (Real.rpow_nonneg hr0.le _) zero_le_one))
      (le_min (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hr0.le _))

/-- **The envelope of the velocity-gradient parts**: for `ν ≥ 2`, on the quadrant,
`|V₀| ≤ A ν^{-2/3 + α_{g,n}} · componentEnvelope ν 1` and
`|V₁| ≤ A ν^{-2/3 + α_{g,n}} · componentEnvelope ν 2`. The term `∂ₓv̄ ∂ᵧΔ₂` of `V₀` has the axis
factor `x₀^{1/2}` only: `∂ₓv̄ = ∂ₓ²ψ̄` vanishes on the axis and is `1/2`-Hölder. -/
theorem exists_abs_temperatureTailVelocity_le (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ A, 0 ≤ A ∧ ∀ ν, 2 ≤ ν → ∀ x ∈ quadrant,
      |temperatureTailVelocity P χ ν 0 x| ≤
          A * ν ^ (-(2 / 3) + (growExponent : ℝ)) * componentEnvelope ν 1 x ∧
        |temperatureTailVelocity P χ ν 1 x| ≤
          A * ν ^ (-(2 / 3) + (growExponent : ℝ)) * componentEnvelope ν 2 x := by
  obtain ⟨Cu, Lu, hCu, hLu, hU⟩ := exists_velocityGradient_bounds hP hχ
  obtain ⟨C, hC0, hC⟩ := exists_hasPointBounds_tails hP hχ
  refine ⟨4 * Cu * C + (Lu + Cu) * C + 2 * Cu * C, by positivity, fun ν hν x hx ↦ ?_⟩
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hx0 : 0 < x 0 := hx.1
  have hr0 : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ by rw [h] at hx0; simp at hx0
  have hg : (0 : ℝ) < growExponent := by norm_num [growExponent]
  set r := ν ^ (-(2 / 3) + (growExponent : ℝ)) with hr
  have hr0' : 0 ≤ r := by positivity
  have hbp : ∀ k : Fin 2, ∀ y ∈ upperHalfPlane, PDE.HasPointBounds (∂[k] (temperatureTail P χ ν))
      y (C * (1 + ‖y‖) ^ (-(2 / 3) : ℝ)) (C * (1 + ‖y‖) ^ ((-(2 / 3) : ℝ) - 1)) := by
    intro k y hy
    have h := (hC ν hν1 y hy).2.2.1 k
    rwa [show (-(2 / 3) : ℝ) - 1 = -(5 / 3) by norm_num]
  have hbz : ∀ k : Fin 2, ∀ y : ℝ^2, ‖y‖ < ν → (∂[k] (temperatureTail P χ ν)) y = 0 := by
    intro k y hy
    obtain ⟨-, h₂⟩ := vorticityTail_eventuallyEq_zero (P := P) hχ hν0 hy
    have hz : (∂[k] fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      funext w; exact partialDeriv_const (i := k) (x := w) (0 : ℝ)
    have := (h₂.partialDeriv k).self_of_nhds
    simpa [hz] using this
  have henv1 := componentEnvelope_nonneg ν 1 hx
  have henv2 := componentEnvelope_nonneg ν 2 hx
  have hgr : -(2 / 3 : ℝ) + growExponent ≤ 0 := by norm_num [growExponent]
  -- the first term of `V₀`
  have hT1 : |(∂[0] (temperatureTail P χ ν)) x| ≤ 4 * C * r * componentEnvelope ν 1 x := by
    have h := abs_le_componentEnvelope_of_pointBounds (i := 1) (by decide) hC0 le_rfl
      (by rw [show envelopeExponent 1 = growExponent from rfl]; exact hgr) hν (hbp 0) (hbz 0)
      (fun p hp0 hp1 ↦ (tail_axis_values hP hχ hν0 hp0 hp1).1) hx
    rwa [show envelopeExponent 1 = growExponent from rfl] at h
  -- the second term of `V₀`
  have hT2 : |(∂[0] fun z ↦ planarStreamVelocity P.streamFunction z 1) x| *
      |(∂[1] (temperatureTail P χ ν)) x| ≤ (Lu + Cu) * C * r * componentEnvelope ν 1 x := by
    by_cases hin : ‖x‖ < ν
    · rw [hbz 1 x hin, abs_zero, mul_zero]; positivity
    push Not at hin
    have h1 : 1 ≤ ‖x‖ := hν1.trans hin
    rw [componentEnvelope_eq_of_one_le (by decide) h1,
      show envelopeExponent 1 = growExponent from rfl, mul_min_of_nonneg _ _ (by positivity)]
    have hb := (hbp 1 x hx.2).abs_le
    have ht : (1 + ‖x‖) ^ (-(2 / 3) : ℝ) ≤ ‖x‖ ^ (-(2 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by norm_num)
    have hν23 : ‖x‖ ^ (-(2 / 3) : ℝ) ≤ ν ^ (-(2 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hν0 hin (by norm_num)
    have hνr : ν ^ (-(2 / 3) : ℝ) ≤ r :=
      Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
    have hb' : |(∂[1] (temperatureTail P χ ν)) x| ≤ C * ‖x‖ ^ (-(2 / 3) : ℝ) :=
      hb.trans (by gcongr)
    refine le_min ?_ ?_
    · -- the axis factor from the Hölder bound of `∂ₓv̄ = ∂ₓ²ψ̄` at the foot
      set p : ℝ^2 := EuclideanSpace.single 1 (x 1) with hp
      have hp1 : 0 < p 1 := by simpa [hp] using hx.2
      have hp0 : p 0 = 0 := by simp [hp]
      have hvan : (∂[0] fun z ↦ planarStreamVelocity P.streamFunction z 1) p = 0 := by
        have h := (tail_axis_values hP hχ hν0 hp0 hp1).2.2.2
        simpa only [planarStreamVelocity_apply_one] using h
      have hH := (hU 0 1).2 x hx.2 p hp1
      rw [hvan, sub_zero, show x - p = x - EuclideanSpace.single 1 (x 1) from rfl,
        norm_sub_single_one, abs_of_pos hx0] at hH
      calc |(∂[0] fun z ↦ planarStreamVelocity P.streamFunction z 1) x| *
            |(∂[1] (temperatureTail P χ ν)) x| ≤
            (Lu * x 0 ^ (1 / 2 : ℝ)) * (C * ‖x‖ ^ (-(2 / 3) : ℝ)) :=
            mul_le_mul hH hb' (abs_nonneg _) (by positivity)
        _ ≤ (Lu * x 0 ^ (1 / 2 : ℝ)) * (C * r) := by gcongr; exact hν23.trans hνr
        _ ≤ (Lu + Cu) * C * r * x 0 ^ (1 / 2 : ℝ) := by
            have : 0 ≤ Cu * C * r * x 0 ^ (1 / 2 : ℝ) := by positivity
            nlinarith
    · have hsplit : ‖x‖ ^ (-(2 / 3) : ℝ) =
          ‖x‖ ^ (-(growExponent : ℝ)) * ‖x‖ ^ (-(2 / 3) + (growExponent : ℝ)) := by
        rw [← Real.rpow_add hr0]; ring_nf
      have hν' : ‖x‖ ^ (-(2 / 3) + (growExponent : ℝ)) ≤ r :=
        Real.rpow_le_rpow_of_nonpos hν0 hin hgr
      calc |(∂[0] fun z ↦ planarStreamVelocity P.streamFunction z 1) x| *
            |(∂[1] (temperatureTail P χ ν)) x| ≤ Cu * (C * ‖x‖ ^ (-(2 / 3) : ℝ)) :=
            mul_le_mul ((hU 0 1).1 x hx.2) hb' (abs_nonneg _) hCu
        _ = Cu * C * (‖x‖ ^ (-(growExponent : ℝ)) * ‖x‖ ^ (-(2 / 3) + (growExponent : ℝ))) := by
            rw [hsplit]; ring
        _ ≤ Cu * C * (‖x‖ ^ (-(growExponent : ℝ)) * r) := by gcongr
        _ ≤ (Lu + Cu) * C * r * ‖x‖ ^ (-(growExponent : ℝ)) := by
            have : 0 ≤ Lu * C * r * ‖x‖ ^ (-(growExponent : ℝ)) := by positivity
            nlinarith
  refine ⟨?_, ?_⟩
  · have e : |temperatureTailVelocity P χ ν 0 x| ≤
        |(∂[0] fun z ↦ planarStreamVelocity P.streamFunction z 0) x| *
            |(∂[0] (temperatureTail P χ ν)) x| +
          |(∂[0] fun z ↦ planarStreamVelocity P.streamFunction z 1) x| *
            |(∂[1] (temperatureTail P χ ν)) x| := by
      rw [temperatureTailVelocity, abs_neg, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
    have t1 := mul_le_mul ((hU 0 0).1 x hx.2) hT1 (abs_nonneg _) hCu
    calc _ ≤ _ := e
      _ ≤ Cu * (4 * C * r * componentEnvelope ν 1 x) +
          (Lu + Cu) * C * r * componentEnvelope ν 1 x := add_le_add t1 hT2
      _ ≤ (4 * Cu * C + (Lu + Cu) * C + 2 * Cu * C) * r * componentEnvelope ν 1 x := by
          have : 0 ≤ 2 * Cu * C * r * componentEnvelope ν 1 x := by positivity
          nlinarith
  · have hb : ∀ y ∈ upperHalfPlane, |temperatureTailVelocity P χ ν 1 y| ≤
        (2 * Cu * C) * (1 + ‖y‖) ^ (-(2 / 3) : ℝ) := by
      intro y hy
      rw [temperatureTailVelocity, abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a0 := mul_le_mul ((hU 1 0).1 y hy) (hbp 0 y hy).abs_le (abs_nonneg _) hCu
      have a1 := mul_le_mul ((hU 1 1).1 y hy) (hbp 1 y hy).abs_le (abs_nonneg _) hCu
      linarith
    have hz : ∀ y : ℝ^2, ‖y‖ < ν → temperatureTailVelocity P χ ν 1 y = 0 := fun y hy ↦ by
      simp [temperatureTailVelocity, hbz 0 y hy, hbz 1 y hy]
    have h := abs_le_componentEnvelope_two_of_bound (by positivity) hgr hν hb hz hx
    calc _ ≤ _ := h
      _ ≤ (4 * Cu * C + (Lu + Cu) * C + 2 * Cu * C) * r * componentEnvelope ν 2 x := by
          have : 0 ≤ (4 * Cu * C + (Lu + Cu) * C) * r * componentEnvelope ν 2 x := by positivity
          nlinarith

/-! ### The tail in `Xᵢ` -/

/-- The temperature components of the tail are the smooth parts plus the velocity-gradient
parts on the open upper half-plane. -/
theorem partialDeriv_temperatureResidualTail_eq_add (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (j : Fin 2) :
    EqOn (temperatureTailSmooth P χ ν j + temperatureTailVelocity P χ ν j)
      (∂[j] (temperatureResidualTail P χ ν)) upperHalfPlane := fun y hy ↦ by
  rw [partialDeriv_temperatureResidualTail hP hχ hν hy j]
  simp only [Pi.add_apply, temperatureTailSmooth, temperatureTailVelocity]
  ring

/-- **The truncation tail of the residual in the norms of the components** (Part I (6.82),
`F̄_M - F̄_2D`): there is `K` with `‖Tᵢ‖_{Xᵢ} ≤ K ν^{-1/6}` for every component and `ν ≥ 2`. It
is the part of the residual comparison that the truncation of the profile causes, and it is
small for `ν` large. Proof: the vorticity component by `isComponentBounded_of_pointBounds`; each
temperature component is a smooth part with point bounds plus a velocity-gradient part with an
envelope bound and a two-point bound. -/
theorem exists_isComponentBounded_residualTail (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ν, 2 ≤ ν → ∀ i, IsComponentBounded ν i ((residualTail P χ ν).component i)
      (K * ν ^ (-(1 / 6) : ℝ)) := by
  obtain ⟨Kω, hKω, hω⟩ := exists_isComponentBounded_residualTail_omega hP hχ
  obtain ⟨KS, hKS, hS⟩ := exists_hasPointBounds_temperatureTailSmooth hP hχ
  obtain ⟨A, hA, hV⟩ := exists_abs_temperatureTailVelocity_le hP hχ
  obtain ⟨L, hL, hVH⟩ := exists_abs_temperatureTailVelocity_holder hP hχ
  set G := ∑ k, holderGapBound k with hGdef
  have hG : ∀ k, holderGapBound k ≤ G := fun k ↦
    Finset.single_le_sum (fun k _ ↦ holderGapBound_nonneg k) (Finset.mem_univ k)
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun k _ ↦ holderGapBound_nonneg k
  set K := Kω + (24 + 36 * G) * KS + 6 * A + G * L with hK
  refine ⟨K, by positivity, fun ν hν i ↦ ?_⟩
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hα := hP.farFieldExponent_mem
  have hgr : -(2 / 3 : ℝ) + growExponent ≤ 0 := by norm_num [growExponent]
  have rate : ∀ e : ℝ, e ≤ -(1 / 6) → ν ^ e ≤ ν ^ (-(1 / 6) : ℝ) := fun e he ↦
    Real.rpow_le_rpow_of_exponent_le hν1 he
  have r1 : ν ^ (-(2 / 3) + (growExponent : ℝ)) ≤ ν ^ (-(1 / 6) : ℝ) :=
    rate _ (by norm_num [growExponent])
  have r2 : ν ^ (-(1 / 2) : ℝ) ≤ ν ^ (-(1 / 6) : ℝ) := rate _ (by norm_num)
  have hp6 : 0 ≤ ν ^ (-(1 / 6) : ℝ) := by positivity
  -- the temperature components
  have temp : ∀ (j : Fin 2) (i' : Fin 3), (i' = 1 ∧ j = 0) ∨ (i' = 2 ∧ j = 1) →
      IsComponentBounded ν i' (∂[j] (temperatureResidualTail P χ ν))
        (((24 + 36 * G) * KS + 6 * A + G * L) * ν ^ (-(1 / 6) : ℝ)) := by
    intro j i' hji
    have hSb : IsComponentBounded ν i' (temperatureTailSmooth P χ ν j)
        ((24 + 36 * G) * KS * ν ^ (-(1 / 6) : ℝ)) := by
      have hb := fun x hx ↦ hS ν hν1 x hx j
      have hz := fun x (hx : ‖x‖ < ν) ↦ temperatureTailSmooth_eventuallyEq_zero (P := P) hχ hν0
        hx j
      rcases hji with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h := isComponentBounded_of_pointBounds (i := 1) (by decide) hKS le_rfl
          (by rw [show envelopeExponent 1 = growExponent from rfl]; exact hgr) hν hb hz
          (fun p hp0 hp1 ↦ temperatureTailSmooth_zero_axis hP hχ hν0 hp0 hp1)
        rw [show envelopeExponent 1 = growExponent from rfl] at h
        refine h.mono ?_
        have := hG 1
        have := mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ (24 + 36 * G) * KS)
        nlinarith [mul_nonneg hKS hp6, mul_nonneg hKS (Real.rpow_nonneg hν0.le
          (-(2 / 3) + (growExponent : ℝ)))]
      · have h := isComponentBounded_two_of_pointBounds hKS hgr hν hb hz
        refine h.mono ?_
        have := hG 2
        have := mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ (24 + 36 * G) * KS)
        nlinarith [mul_nonneg hKS hp6, mul_nonneg hKS (Real.rpow_nonneg hν0.le
          (-(2 / 3) + (growExponent : ℝ)))]
    have hVb : IsComponentBounded ν i' (temperatureTailVelocity P χ ν j)
        ((6 * A + G * L) * ν ^ (-(1 / 6) : ℝ)) := by
      have hf : ∀ x ∈ quadrant, |temperatureTailVelocity P χ ν j x| ≤
          (A * ν ^ (-(2 / 3) + (growExponent : ℝ))) * componentEnvelope ν i' x := by
        intro x hx
        rcases hji with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hV ν hν x hx).1
        · exact (hV ν hν x hx).2
      have h := isComponentBounded_of_envelope hν (by positivity) (by positivity) hf
        (fun x hx z hz ↦ hVH ν hν i' j x hx z hz)
      refine h.mono ?_
      have g' := hG i'
      have a1 := mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 6 * A)
      have a2 : holderGapBound i' * (L * ν ^ (-(1 / 2) : ℝ)) ≤ G * (L * ν ^ (-(1 / 6) : ℝ)) :=
        mul_le_mul g' (mul_le_mul_of_nonneg_left r2 hL) (by positivity) hG0
      nlinarith
    refine ((hSb.add hVb).congr fun x hx ↦
      partialDeriv_temperatureResidualTail_eq_add hP hχ hν0 j hx.2).mono (le_of_eq ?_)
    ring
  fin_cases i
  · refine ((hω ν hν).mono ?_)
    have : max P.farFieldExponent (-(2 / 3)) + 1 / 7 ≤ -(1 / 6) := by
      have : max P.farFieldExponent (-(2 / 3)) ≤ -(1 / 3) := max_le hα.2.le (by norm_num)
      linarith
    have h1 := mul_le_mul_of_nonneg_left (rate _ this) hKω
    have : 0 ≤ ((24 + 36 * G) * KS + 6 * A + G * L) * ν ^ (-(1 / 6) : ℝ) := by positivity
    rw [hK]; nlinarith
  · refine (temp 0 1 (Or.inl ⟨rfl, rfl⟩)).mono ?_
    rw [hK]; nlinarith [mul_nonneg hKω hp6]
  · refine (temp 1 2 (Or.inr ⟨rfl, rfl⟩)).mono ?_
    rw [hK]; nlinarith [mul_nonneg hKω hp6]

end Euler.BoundaryBlowup
