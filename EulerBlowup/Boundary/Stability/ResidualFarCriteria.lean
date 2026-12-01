/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ResidualComparison
public import EulerBlowup.Boundary.Stability.ProfileVelocityHolder
public import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoffBounds
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Criteria for the norms `Xᵢ` away from the origin

## Motivation

Away from the origin the comparison terms are products of a small factor from the velocity
comparison and a decaying factor from the profile. Which bounds of the two factors give a bound
of the product in a norm `Xᵢ`, with its sup weights that are singular on the axis and its
weighted Hölder seminorm? (step 4 of the Euler outline, the comparisons of Part I,
Sections 6.4.5 and 6.4.9; question `bb-euler`)

## The idea

Criteria by which the far part `(1 - ζ) R'`, `ζ = radialCutoff (1/2)`, of the jet-corrected lower
order part of the residual difference is bounded term by term in the norms `Xᵢ`:

* the axis factor `x₀^{1/2}` from the foot `(0, x₂)` (`abs_le_mul_of_foot_of_pointBounds`) and the
  envelope away from the origin (`abs_le_componentEnvelope_of_far`);
* terms with value and gradient bounds (`isComponentBounded_far_of_pointBounds`,
  `isComponentBounded_far_smoothTerm`);
* products of a gradient of the velocity difference, Hölder in the two-point forms of the
  profile velocity comparison, with a `C¹` factor (`abs_holderWeight_mul_sub_le_of_far_near`,
  `isComponentBounded_far_roughTerm`).

The point bounds are stated with `⟨x⟩ = 1 + |x|`: a value bound `G ⟨x⟩^a` and a gradient bound
`G ⟨x⟩^{a-1}`. The axis factor comes from the mean value inequality along the horizontal
segment from the foot, on which `⟨w⟩ ≥ ⟨x⟩/2`.

## Main results

* `isComponentBounded_far_smoothTerm`: a term `(1 - ζ) v g` without a derivative of the
  velocity difference is bounded in `Xᵢ`, for a factor `v` with the point bounds
  `(V₀ ⟨x⟩^p, V₀ ⟨x⟩^{p-1})` and a profile factor `g` with `(G ⟨x⟩^a, G ⟨x⟩^{a-1})` vanishing
  beyond `R`, `0 ≤ p`, `p + a ≤ -eᵢ` (all such factors, `ν ≥ 2`).
* `isComponentBounded_far_roughTerm`: a term `(1 - ζ) D g` with a gradient `D` of the velocity
  difference, bounded by `ε` with the far and near two-point bounds, and a profile factor `g`
  with `a ≤ -2/3` (all such factors, `ν ≥ 2`).
* `isComponentBounded_far_of_pointBounds`, `isComponentBounded_far_of_holder`: the criteria
  from value and gradient bounds `(A ⟨x⟩^{1/3}, A ⟨x⟩^{-2/3})`, with the constant
  `(48 + 576 Gᵢ) A`, and from a two-point bound, with the constant `48 A + Gᵢ L`.
* `abs_holderWeight_mul_sub_le_of_far_near`:
  `|ψ₁ D V (x) - ψ₁ D V (z)| ≤ 6000 ε M |x - z|^{1/2}` on the quadrant.
* `abs_le_mul_of_foot_of_pointBounds`: `|g(x)| ≤ 8 G x₀ ⟨x⟩^{a-1}` for a function with point
  bounds that vanishes at the foot of `x`, `|x| ≥ 1/2`; `abs_le_componentEnvelope_of_far`: the
  envelope away from the origin.
* `exists_hasPointBounds_one_sub_radialCutoff`: the far cutoff `1 - ζ` has the point bounds
  `(1, B ⟨x⟩^{-1})` and vanishes near the points of `|x| < 1/2`; `rpow_le_holderWeight_zero`:
  `ψ₁(y) ≥ |y|^{-1/6}/5`; `one_add_norm_pos`, `one_le_one_add_norm`.

## Relations

The norms `IsComponentBounded` and the envelope `componentEnvelope` with
`isComponentBounded_of_envelope` are in `InnerComparisons.lean` and `ComponentBounds.lean`. The
two-point forms are those of `IsVelocityHolderClose`, proved for the profile in
`ProfileVelocityHolder.lean`.

`ResidualFar.lean`, `CouplingSource.lean`, `FiniteRankLocalFar.lean` and
`FiniteRankNonlocalFar.lean` use the two term criteria for the far parts of the residual, of
the coupling source and of the finite-rank comparison. `CouplingTail.lean` and
`CouplingTailHessian.lean` use the axis bound and the Hölder criterion.
`rpow_le_holderWeight_zero` is used in six modules.

## What stays open

Nothing in this module. The constants `8`, `48`, `576` and `6000` are not sharp.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Sections 6.4.5 and 6.4.9.
-/

@[expose] public noncomputable section

open PDE (norm_fderiv_le_sum_norm_partialDeriv)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open PDE (advectiveDerivative)
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### Powers of `⟨x⟩ = 1 + |x|` -/

/-- `1 + |x| > 0`. -/
theorem one_add_norm_pos (x : ℝ^2) : 0 < 1 + ‖x‖ := by positivity

/-- `1 ≤ 1 + |x|`. -/
theorem one_le_one_add_norm (x : ℝ^2) : 1 ≤ 1 + ‖x‖ := by
  linarith [norm_nonneg x]

/-- `x₀ ⟨x⟩^{a-1} ≤ x₀^{1/2}` for `0 < x₀ ≤ ⟨x⟩` and `a ≤ 1/2`. -/
private theorem mul_rpow_le_sqrt {x₀ t a : ℝ} (h0 : 0 < x₀) (hxt : x₀ ≤ t) (ht : 1 ≤ t)
    (ha : a ≤ 1 / 2) : x₀ * t ^ (a - 1) ≤ x₀ ^ (1 / 2 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have e1 : x₀ = x₀ ^ (1 / 2 : ℝ) * x₀ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have e2 : t ^ (1 / 2 : ℝ) * t ^ (a - 1) = t ^ (a - 1 / 2) := by
    rw [← Real.rpow_add ht0]; ring_nf
  have h3 : t ^ (a - 1 / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  calc x₀ * t ^ (a - 1) = x₀ ^ (1 / 2 : ℝ) * (x₀ ^ (1 / 2 : ℝ) * t ^ (a - 1)) := by
        nth_rewrite 1 [e1]; ring
    _ ≤ x₀ ^ (1 / 2 : ℝ) * (t ^ (1 / 2 : ℝ) * t ^ (a - 1)) := by
        gcongr
    _ = x₀ ^ (1 / 2 : ℝ) * t ^ (a - 1 / 2) := by rw [e2]
    _ ≤ x₀ ^ (1 / 2 : ℝ) * 1 := by gcongr
    _ = x₀ ^ (1 / 2 : ℝ) := mul_one _


/-! ### The axis factor -/

/-- **The axis bound from point bounds**: a function with the point bounds
`(G ⟨w⟩^a, G ⟨w⟩^{a-1})` on the open upper half-plane, `-2 ≤ a ≤ 1`, that vanishes at the foot
`(0, x₁)` of a point `x` of the quadrant with `|x| ≥ 1/2` satisfies `|g(x)| ≤ 8 G x₀ ⟨x⟩^{a-1}`:
by the mean value inequality from the foot where `x₁ ≥ |x|/2`, directly where `x₀ ≥ |x|/2`. -/
theorem abs_le_mul_of_foot_of_pointBounds {g : ℝ^2 → ℝ} {G a : ℝ} (hG : 0 ≤ G) (ha : -2 ≤ a)
    (ha1 : a ≤ 1)
    (hb : ∀ w ∈ upperHalfPlane, PDE.HasPointBounds g w (G * (1 + ‖w‖) ^ a)
      (G * (1 + ‖w‖) ^ (a - 1)))
    {x : ℝ^2} (hx : x ∈ quadrant) (hx2 : 1 / 2 ≤ ‖x‖)
    (hfoot : g (EuclideanSpace.single 1 (x 1)) = 0) :
    |g x| ≤ 8 * G * x 0 * (1 + ‖x‖) ^ (a - 1) := by
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  set t := 1 + ‖x‖ with ht
  have ht0 : 0 < t := one_add_norm_pos x
  have hpt : (0 : ℝ) ≤ t ^ (a - 1) := Real.rpow_nonneg ht0.le _
  by_cases hfar : ‖x‖ ≤ 2 * x 0
  -- `x₀ ≥ |x|/2`: then `⟨x⟩ ≤ 6 x₀` and the value bound gives the claim
  · have hgx : |g x| ≤ G * t ^ a := (hb x hx1).abs_le
    have e : t ^ a = t ^ (a - 1) * t := by
      rw [← Real.rpow_add_one ht0.ne']; ring_nf
    have htx : t ≤ 6 * x 0 := by rw [ht]; linarith
    calc |g x| ≤ G * (t ^ (a - 1) * t) := by rw [← e]; exact hgx
      _ ≤ G * (t ^ (a - 1) * (6 * x 0)) := by gcongr
      _ ≤ 8 * G * x 0 * t ^ (a - 1) := by nlinarith [mul_nonneg hG (mul_nonneg hpt hx0.le)]
  -- otherwise `x₁ ≥ |x|/2`: on the horizontal segment from the foot `⟨w⟩ ≥ ⟨x⟩/2`, so the
  -- gradient is at most `8 G ⟨x⟩^{a-1}` there, and the mean value inequality applies
  · push Not at hfar
    set p : ℝ^2 := EuclideanSpace.single 1 (x 1) with hp
    have hp1 : p 1 = x 1 := by simp [hp]
    have hseg : ∀ w ∈ segment ℝ p x, w 1 = x 1 := by
      rintro w ⟨a', b', -, -, hab, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp1]
      rw [← add_mul, hab, one_mul]
    have hsq := EuclideanSpace.norm_sq_fin_two x
    have hx1r : ‖x‖ / 2 ≤ x 1 := by nlinarith
    have hD : ∀ w ∈ segment ℝ p x, ‖fderiv ℝ g w‖ ≤ 8 * G * t ^ (a - 1) := by
      intro w hw
      have hwU : w ∈ upperHalfPlane := by
        change 0 < w 1; rw [hseg w hw]; exact hx1
      have hw1 : x 1 ≤ ‖w‖ := by
        rw [← hseg w hw]; exact (le_abs_self _).trans (abs_apply_le_norm w 1)
      have hle : t / 2 ≤ 1 + ‖w‖ := by rw [ht]; linarith
      have e1 : (1 + ‖w‖) ^ (a - 1) ≤ (t / 2) ^ (a - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
      have e2 : (t / 2) ^ (a - 1) = 2 ^ (1 - a) * t ^ (a - 1) := by
        rw [Real.div_rpow ht0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
        ring_nf
      have e3 : (2 : ℝ) ^ (1 - a) ≤ 8 := by
        calc (2 : ℝ) ^ (1 - a) ≤ 2 ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 8 := by norm_num
      calc ‖fderiv ℝ g w‖ ≤ G * (1 + ‖w‖) ^ (a - 1) := (hb w hwU).norm_fderiv_le
        _ ≤ G * (2 ^ (1 - a) * t ^ (a - 1)) := by rw [← e2]; gcongr
        _ ≤ G * (8 * t ^ (a - 1)) := by gcongr
        _ = 8 * G * t ^ (a - 1) := by ring
    have hfoot' := abs_le_mul_abs_of_foot (fun w hw ↦ (hb w (by
      change 0 < w 1; rw [hseg w hw]; exact hx1)).differentiableAt) hfoot hD
    rw [abs_of_pos hx0] at hfoot'
    calc |g x| ≤ 8 * G * t ^ (a - 1) * x 0 := hfoot'
      _ = 8 * G * x 0 * t ^ (a - 1) := by ring

/-! ### The envelope away from the origin -/

/-- **The envelope away from the origin**: at a point of the quadrant with `|x| ≥ 1/2`, a value
bounded by `A ⟨x⟩^{-eᵢ}` and, unless `i = 2` and `|x| ≥ ν/2`, by `A x₀^{1/2}`, is at most
`8 A` times the envelope `componentEnvelope ν i`. -/
theorem abs_le_componentEnvelope_of_far {ν : ℝ} (i : Fin 3) {f : ℝ^2 → ℝ} {A : ℝ}
    (hA : 0 ≤ A) {x : ℝ^2} (hx : x ∈ quadrant) (hx2 : 1 / 2 ≤ ‖x‖)
    (hV : |f x| ≤ A * (1 + ‖x‖) ^ (-envelopeExponent i))
    (hAx : (i ≠ 2 ∨ ‖x‖ < ν / 2) → |f x| ≤ A * x 0 ^ (1 / 2 : ℝ)) :
    |f x| ≤ 8 * A * componentEnvelope ν i x := by
  have hx0 : 0 < x 0 := hx.1
  have hr0 : 0 < ‖x‖ := by linarith
  have he0 : 0 ≤ envelopeExponent i := by
    fin_cases i <;> norm_num [envelopeExponent, growExponent]
  set t := 1 + ‖x‖ with ht
  have hrt : ‖x‖ ≤ t := by rw [ht]; linarith
  have hte : t ^ (-envelopeExponent i) ≤ ‖x‖ ^ (-envelopeExponent i) :=
    Real.rpow_le_rpow_of_nonpos hr0 hrt (by linarith)
  have hte1 : t ^ (-envelopeExponent i) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_norm x) (by linarith)
  unfold componentEnvelope
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h
    have e : envelopeExponent 2 = growExponent := by simp [envelopeExponent]
    rw [e] at hV hte
    calc |f x| ≤ A * t ^ (-(growExponent : ℝ)) := hV
      _ ≤ A * ‖x‖ ^ (-(growExponent : ℝ)) := by gcongr
      _ ≤ 8 * A * ‖x‖ ^ (-(growExponent : ℝ)) := by
          have : 0 ≤ A * ‖x‖ ^ (-(growExponent : ℝ)) := by positivity
          nlinarith
  · have hAx' := hAx (by
      by_contra hc
      push Not at hc
      exact h ⟨hc.1, hc.2⟩)
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · -- the axis part
      have hm : 1 / 8 ≤ min (‖x‖ ^ (5 / 2 : ℝ)) 1 := by
        rcases le_total ‖x‖ 1 with h1 | h1
        · have e1 : ‖x‖ ^ (3 : ℝ) ≤ ‖x‖ ^ (5 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hr0 h1 (by norm_num)
          have e2 : (1 / 2 : ℝ) ^ (3 : ℝ) ≤ ‖x‖ ^ (3 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) hx2 (by norm_num)
          have e3 : (1 / 2 : ℝ) ^ (3 : ℝ) = 1 / 8 := by norm_num
          exact le_min (by linarith) (by norm_num)
        · exact le_min (by linarith [Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 5 / 2)])
            (by norm_num)
      have hs : 0 ≤ x 0 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
      calc |f x| ≤ A * x 0 ^ (1 / 2 : ℝ) := hAx'
        _ = 8 * A * (x 0 ^ (1 / 2 : ℝ) * (1 / 8)) := by ring
        _ ≤ 8 * A * (x 0 ^ (1 / 2 : ℝ) * min (‖x‖ ^ (5 / 2 : ℝ)) 1) := by gcongr
    · -- the radial part
      have hq : 1 / 2 ≤ ‖x‖ ^ (1 / 4 : ℝ) := by
        rcases le_total ‖x‖ 1 with h1 | h1
        · have e := Real.rpow_le_rpow_of_exponent_ge hr0 h1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
          rw [Real.rpow_one] at e
          linarith
        · linarith [Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hmin : t ^ (-envelopeExponent i) / 2 ≤
          min (‖x‖ ^ (1 / 4 : ℝ)) (‖x‖ ^ (-envelopeExponent i)) :=
        le_min (by linarith) (by linarith [Real.rpow_nonneg hr0.le (-envelopeExponent i)])
      calc |f x| ≤ A * t ^ (-envelopeExponent i) := hV
        _ = 2 * A * (t ^ (-envelopeExponent i) / 2) := by ring
        _ ≤ 8 * A * min (‖x‖ ^ (1 / 4 : ℝ)) (‖x‖ ^ (-envelopeExponent i)) := by
            have : 0 ≤ A * (t ^ (-envelopeExponent i) / 2) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hmin hA]

/-! ### The criteria away from the origin -/

/-- **The criterion away from the origin from point bounds**: a function vanishing near the points
of `|x| < 1/2`, with the point bounds `(A ⟨x⟩^{1/3}, A ⟨x⟩^{-2/3})` on the quadrant, bounded by
`A ⟨x⟩^{-eᵢ}` and, unless `i = 2` and `|x| ≥ ν/2`, by `A x₀^{1/2}`, is bounded in `Xᵢ` by
`(48 + 576 Gᵢ) A`. -/
theorem isComponentBounded_far_of_pointBounds {ν : ℝ} (hν : 2 ≤ ν) (i : Fin 3) {f : ℝ^2 → ℝ}
    {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ x ∈ quadrant, PDE.HasPointBounds f x (A * (1 + ‖x‖) ^ (1 / 3 : ℝ))
      (A * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)))
    (hz : ∀ x : ℝ^2, ‖x‖ < 1 / 2 → f =ᶠ[𝓝 x] fun _ ↦ 0)
    (hV : ∀ x ∈ quadrant, |f x| ≤ A * (1 + ‖x‖) ^ (-envelopeExponent i))
    (hAx : ∀ x ∈ quadrant, (i ≠ 2 ∨ ‖x‖ < ν / 2) → |f x| ≤ A * x 0 ^ (1 / 2 : ℝ)) :
    IsComponentBounded ν i f ((48 + 576 * holderGapBound i) * A) := by
  have hpos : ∀ y ∈ quadrant, 0 < ‖y‖ := fun y hy ↦ norm_pos_iff.2 fun h ↦ by
    have := hy.1; rw [h] at this; simp at this
  -- the value bound in the two-scale form: `f` vanishes for `|y| < 1/2`, and `⟨y⟩ ≤ 3 |y|` beyond
  have h1 : ∀ y ∈ quadrant, |f y| ≤ 16 * A * min (‖y‖ ^ (3 : ℝ)) (‖y‖ ^ (1 / 3 : ℝ)) := by
    intro y hy
    have hr := hpos y hy
    by_cases hy2 : ‖y‖ < 1 / 2
    · rw [(hz y hy2).self_of_nhds, abs_zero]; positivity
    push Not at hy2
    set t := 1 + ‖y‖ with ht
    have ht1 : 1 ≤ t := one_le_one_add_norm y
    have ht3 : t ≤ 3 * ‖y‖ := by rw [ht]; linarith
    have e1 : t ^ (1 / 3 : ℝ) ≤ t := by
      have := Real.rpow_le_rpow_of_exponent_le ht1 (show (1 / 3 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have e2 : 3 * ‖y‖ ≤ 16 * ‖y‖ ^ (3 : ℝ) := by
      have h3 : ‖y‖ ^ (3 : ℝ) = ‖y‖ ^ (3 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
      rw [h3]
      have hsq : 1 / 4 ≤ ‖y‖ ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq hr.le]
    have e3 : t ^ (1 / 3 : ℝ) ≤ 16 * ‖y‖ ^ (1 / 3 : ℝ) := by
      calc t ^ (1 / 3 : ℝ) ≤ (3 * ‖y‖) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) ht3 (by norm_num)
        _ = 3 ^ (1 / 3 : ℝ) * ‖y‖ ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) hr.le
        _ ≤ 16 * ‖y‖ ^ (1 / 3 : ℝ) := by
            gcongr
            calc (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ ≤ 16 := by norm_num
    have hm : t ^ (1 / 3 : ℝ) ≤ 16 * min (‖y‖ ^ (3 : ℝ)) (‖y‖ ^ (1 / 3 : ℝ)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 16)]
      exact le_min (by linarith) e3
    calc |f y| ≤ A * t ^ (1 / 3 : ℝ) := (hb y hy).abs_le
      _ ≤ A * (16 * min (‖y‖ ^ (3 : ℝ)) (‖y‖ ^ (1 / 3 : ℝ))) := by gcongr
      _ = 16 * A * min (‖y‖ ^ (3 : ℝ)) (‖y‖ ^ (1 / 3 : ℝ)) := by ring
  -- the gradient bound in the two-scale form
  have h2 : ∀ y ∈ quadrant, ‖fderiv ℝ f y‖ ≤
      16 * A * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (-(2 / 3) : ℝ)) := by
    intro y hy
    have hr := hpos y hy
    by_cases hy2 : ‖y‖ < 1 / 2
    · rw [(hz y hy2).fderiv_eq]; simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]
      have : 0 ≤ min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (-(2 / 3) : ℝ)) :=
        le_min (by positivity) (by positivity)
      positivity
    push Not at hy2
    set t := 1 + ‖y‖ with ht
    have ht1 : 1 ≤ t := one_le_one_add_norm y
    have e1 : t ^ (-(2 / 3) : ℝ) ≤ ‖y‖ ^ (-(2 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hr (by rw [ht]; linarith) (by norm_num)
    have e2 : t ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    have e3 : 1 ≤ 16 * ‖y‖ ^ (2 : ℝ) := by
      have h2' : ‖y‖ ^ (2 : ℝ) = ‖y‖ ^ (2 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
      rw [h2']
      nlinarith
    have hm : t ^ (-(2 / 3) : ℝ) ≤ 16 * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (-(2 / 3) : ℝ)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 16)]
      exact le_min (by linarith) (by linarith [Real.rpow_nonneg hr.le (-(2 / 3) : ℝ)])
    calc ‖fderiv ℝ f y‖ ≤ A * t ^ (-(2 / 3) : ℝ) := (hb y hy).norm_fderiv_le
      _ ≤ A * (16 * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (-(2 / 3) : ℝ))) := by gcongr
      _ = 16 * A * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (-(2 / 3) : ℝ)) := by ring
  -- the two sup norms from the envelope, the Hölder seminorm from the two-scale bounds
  refine (isComponentBounded_of_envelope hν (A := 8 * A) (L := 576 * A) (by positivity)
    (by positivity) (fun x hx ↦ ?_) (fun x hx z hz' ↦ ?_)).mono (le_of_eq (by ring))
  · by_cases hx2 : ‖x‖ < 1 / 2
    · rw [(hz x hx2).self_of_nhds, abs_zero]
      exact mul_nonneg (by positivity) (componentEnvelope_nonneg ν i hx)
    push Not at hx2
    exact abs_le_componentEnvelope_of_far i hA hx hx2 (hV x hx) (hAx x hx)
  · have h := abs_mul_holderWeight_sub_le_of_rpow_bounds i (A := 16 * A) (by positivity)
      (fun y hy ↦ (hb y hy).differentiableAt) h1 h2 hx hz'
    calc _ ≤ 36 * (16 * A) * ‖x - z‖ ^ (1 / 2 : ℝ) := h
      _ = 576 * A * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring

/-- **The criterion away from the origin from a two-point bound**: a function vanishing on
`|x| < 1/2`, bounded by `A ⟨x⟩^{-eᵢ}` and, unless `i = 2` and `|x| ≥ ν/2`, by `A x₀^{1/2}`, with
`|f ψᵢ (x) - f ψᵢ (z)| ≤ L |x - z|^{1/2}` on the quadrant, is bounded in `Xᵢ` by
`48 A + Gᵢ L`. -/
theorem isComponentBounded_far_of_holder {ν : ℝ} (hν : 2 ≤ ν) (i : Fin 3) {f : ℝ^2 → ℝ}
    {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hz : ∀ x ∈ quadrant, ‖x‖ < 1 / 2 → f x = 0)
    (hV : ∀ x ∈ quadrant, |f x| ≤ A * (1 + ‖x‖) ^ (-envelopeExponent i))
    (hAx : ∀ x ∈ quadrant, (i ≠ 2 ∨ ‖x‖ < ν / 2) → |f x| ≤ A * x 0 ^ (1 / 2 : ℝ))
    (hH : ∀ x ∈ quadrant, ∀ z ∈ quadrant,
      |f x * holderWeight i x - f z * holderWeight i z| ≤ L * ‖x - z‖ ^ (1 / 2 : ℝ)) :
    IsComponentBounded ν i f (48 * A + holderGapBound i * L) := by
  refine (isComponentBounded_of_envelope hν (A := 8 * A) (L := L) (by positivity) hL
    (fun x hx ↦ ?_) hH).mono (le_of_eq (by ring))
  by_cases hx2 : ‖x‖ < 1 / 2
  · rw [hz x hx hx2, abs_zero]
    exact mul_nonneg (by positivity) (componentEnvelope_nonneg ν i hx)
  push Not at hx2
  exact abs_le_componentEnvelope_of_far i hA hx hx2 (hV x hx) (hAx x hx)

/-! ### Products with a gradient of the velocity difference -/

/-- Points of a segment between two points of the quadrant of norm at least `r ≥ 0` have norm at
least `r / 2`. -/
private theorem le_norm_of_mem_segment {x z w : ℝ^2} {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) (hxr : r ≤ ‖x‖) (hzr : r ≤ ‖z‖) (hw : w ∈ segment ℝ x z) :
    r / 2 ≤ ‖w‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  have hw0 : (a • x + b • z) 0 = a * x 0 + b * z 0 := by simp
  have hw1 : (a • x + b • z) 1 = a * x 1 + b * z 1 := by simp
  have hsq := EuclideanSpace.norm_sq_fin_two (a • x + b • z)
  rw [hw0, hw1] at hsq
  have hx2 := EuclideanSpace.norm_sq_fin_two x
  have hz2 := EuclideanSpace.norm_sq_fin_two z
  have h1 : a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖z‖ ^ 2 ≤ ‖a • x + b • z‖ ^ 2 := by
    rw [hsq, hx2, hz2]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg hx.1.le hz.1.le),
      mul_nonneg (mul_nonneg ha hb) (mul_nonneg hx.2.le hz.2.le)]
  have hxr2 : r ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hr hxr 2
  have hzr2 : r ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hr hzr 2
  have hab2 : 1 / 2 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : (r / 2) ^ 2 ≤ ‖a • x + b • z‖ ^ 2 := by
    have e1 : a ^ 2 * r ^ 2 ≤ a ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hxr2 (sq_nonneg a)
    have e2 : b ^ 2 * r ^ 2 ≤ b ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hzr2 (sq_nonneg b)
    nlinarith [sq_nonneg r]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num)).1 h2

/-- `r^{-e} ≤ 256` for `r ≥ 1/4` and `0 ≤ e ≤ 4`. -/
private theorem rpow_neg_le_of_quarter_le {r e : ℝ} (hr : 1 / 4 ≤ r) (he : 0 ≤ e)
    (he4 : e ≤ 4) : r ^ (-e) ≤ 256 := by
  calc r ^ (-e) ≤ (1 / 4 : ℝ) ^ (-e) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hr (by linarith)
    _ = 4 ^ e := by
        rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
    _ ≤ 4 ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he4
    _ = 256 := by norm_num

/-- The Hölder weights away from the origin: for `|y| ≥ 1/4`, `ψᵢ(y) ≤ 800 ⟨y⟩^{1/6}` and
`|Dψᵢ(y)| ≤ 1600`. -/
private theorem holderWeight_le_of_quarter_le (i : Fin 3) {y : ℝ^2} (hy : 1 / 4 ≤ ‖y‖) :
    holderWeight i y ≤ 800 * (1 + ‖y‖) ^ (1 / 6 : ℝ) ∧
      ‖fderiv ℝ (holderWeight i) y‖ ≤ 1600 := by
  have hy0 : y ≠ 0 := fun h ↦ by rw [h, norm_zero] at hy; norm_num at hy
  obtain ⟨-, hψ, hψ'⟩ := holderWeight_bounds i hy0
  have h1 := rpow_neg_le_of_quarter_le hy (by norm_num : (0 : ℝ) ≤ 5 / 2) (by norm_num)
  have h2 := rpow_neg_le_of_quarter_le hy (by norm_num : (0 : ℝ) ≤ 7 / 2) (by norm_num)
  have h3 := rpow_neg_le_of_quarter_le hy (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num)
  have ht : ‖y‖ ^ (1 / 6 : ℝ) ≤ (1 + ‖y‖) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num)
  have ht1 : 1 ≤ (1 + ‖y‖) ^ (1 / 6 : ℝ) :=
    Real.one_le_rpow (one_le_one_add_norm y) (by norm_num)
  refine ⟨?_, ?_⟩
  · calc holderWeight i y ≤ 3 * (‖y‖ ^ (-(5 / 2) : ℝ) + ‖y‖ ^ (1 / 6 : ℝ)) := hψ
      _ ≤ 3 * (256 + (1 + ‖y‖) ^ (1 / 6 : ℝ)) := by gcongr
      _ ≤ 800 * (1 + ‖y‖) ^ (1 / 6 : ℝ) := by nlinarith
  · calc _ ≤ 3 * (‖y‖ ^ (-(7 / 2) : ℝ) + ‖y‖ ^ (-(5 / 6) : ℝ)) := hψ'
      _ ≤ 3 * (256 + 256) := by gcongr
      _ ≤ 1600 := by norm_num

/-- `ψ₁(y) ≥ |y|^{-1/6}/5`. -/
theorem rpow_le_holderWeight_zero (y : ℝ^2) :
    ‖y‖ ^ (-(1 / 6) : ℝ) / 5 ≤ holderWeight 0 y := by
  have e : holderWeight 0 y = ‖y‖ ^ (-2 : ℝ) + 1 / 2 * ‖y‖ ^ (-1 : ℝ) +
      1 / 5 * ‖y‖ ^ (-(1 / 6) : ℝ) + 0 * ‖y‖ ^ (0 : ℝ) := by
    simp only [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
    norm_num
  rw [e]
  have := Real.rpow_nonneg (norm_nonneg y) (-2 : ℝ)
  have := Real.rpow_nonneg (norm_nonneg y) (-1 : ℝ)
  nlinarith

/-- **Products with a gradient of the velocity difference**: let `D` be bounded by `ε` on the
quadrant inside `|x| ≤ R + 1`, with the far two-point bound
`|ψ₁ D(x) - ψ₁ D(z)| ≤ ε |x - z|^{1/2}` for `1 ≤ |x|, |z| ≤ R + 1` and the near one
`|D(x) - D(z)| ≤ ε |x - z|^{1/2}` for `|x|, |z| ≤ 2`, and let `V` vanish on `|x| < 1/2` and beyond
`R` with the point bounds `(M ⟨x⟩^{-1/6}, M ⟨x⟩^{-1/6})` on the quadrant. Then
`|ψ₁ D V (x) - ψ₁ D V (z)| ≤ 6000 ε M |x - z|^{1/2}` on the quadrant. -/
theorem abs_holderWeight_mul_sub_le_of_far_near {D V : ℝ^2 → ℝ} {ε M R : ℝ} (hε : 0 ≤ ε)
    (hM : 0 ≤ M) (hD : ∀ x ∈ quadrant, ‖x‖ ≤ R + 1 → |D x| ≤ ε)
    (hfar : ∀ x ∈ quadrant, ∀ z ∈ quadrant, 1 ≤ ‖x‖ → 1 ≤ ‖z‖ → ‖x‖ ≤ R + 1 → ‖z‖ ≤ R + 1 →
      |holderWeight 0 x * D x - holderWeight 0 z * D z| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hnear : ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
      |D x - D z| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hV0 : ∀ x ∈ quadrant, ‖x‖ < 1 / 2 ∨ R < ‖x‖ → V x = 0)
    (hV : ∀ x ∈ quadrant, PDE.HasPointBounds V x (M * (1 + ‖x‖) ^ (-(1 / 6) : ℝ))
      (M * (1 + ‖x‖) ^ (-(1 / 6) : ℝ)))
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) :
    |holderWeight 0 x * D x * V x - holderWeight 0 z * D z * V z| ≤
      6000 * ε * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  set U : ℝ^2 → ℝ := fun y ↦ holderWeight 0 y * D y with hU
  have hpow : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  -- the factor `V` where it does not vanish
  have hsupp : ∀ y ∈ quadrant, V y ≠ 0 → 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R := fun y hy hVy ↦ by
    by_contra hc
    rw [not_and_or] at hc
    push Not at hc
    exact hVy (hV0 y hy hc)
  -- `|U| ≤ 800 ε ⟨y⟩^{1/6}` where `V` does not vanish
  have hUle : ∀ y ∈ quadrant, 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ R + 1 →
      |U y| ≤ 800 * ε * (1 + ‖y‖) ^ (1 / 6 : ℝ) := by
    intro y hy hy2 hyR
    have hψ := (holderWeight_le_of_quarter_le 0 (by linarith : 1 / 4 ≤ ‖y‖)).1
    have hψ0 : 0 ≤ holderWeight 0 y := (holderWeight_pos 0 (fun h ↦ by
      rw [h, norm_zero] at hy2; norm_num at hy2)).le
    rw [hU, abs_mul, abs_of_nonneg hψ0]
    calc holderWeight 0 y * |D y| ≤ (800 * (1 + ‖y‖) ^ (1 / 6 : ℝ)) * ε :=
          mul_le_mul hψ (hD y hy hyR) (abs_nonneg _) (by positivity)
      _ = 800 * ε * (1 + ‖y‖) ^ (1 / 6 : ℝ) := by ring
  have hVle : ∀ y ∈ quadrant, |V y| ≤ M := fun y hy ↦ (hV y hy).abs_le.trans
    (mul_le_of_le_one_right hM (Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_norm y)
      (by norm_num)))
  -- the sup bound of `U V`
  have hsup : ∀ y ∈ quadrant, |U y * V y| ≤ 800 * ε * M := by
    intro y hy
    by_cases hVy : V y = 0
    · rw [hVy, mul_zero, abs_zero]; positivity
    obtain ⟨hy2, hyR⟩ := hsupp y hy hVy
    have ht0 := one_add_norm_pos y
    rw [abs_mul]
    calc |U y| * |V y| ≤ (800 * ε * (1 + ‖y‖) ^ (1 / 6 : ℝ)) *
          (M * (1 + ‖y‖) ^ (-(1 / 6) : ℝ)) :=
          mul_le_mul (hUle y hy hy2 (by linarith)) (hV y hy).abs_le (abs_nonneg _)
            (by positivity)
      _ = 800 * ε * M * ((1 + ‖y‖) ^ (1 / 6 : ℝ) * (1 + ‖y‖) ^ (-(1 / 6) : ℝ)) := by ring
      _ = 800 * ε * M := by rw [← Real.rpow_add ht0]; norm_num
  have hmain : |U x * V x - U z * V z| ≤ 6000 * ε * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    by_cases hfar' : 1 ≤ ‖x - z‖
    · have h1 : 1 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow hfar' (by norm_num)
      calc |U x * V x - U z * V z| ≤ |U x * V x| + |U z * V z| := abs_sub _ _
        _ ≤ 800 * ε * M + 800 * ε * M := add_le_add (hsup x hx) (hsup z hz)
        _ ≤ 6000 * ε * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by nlinarith [mul_nonneg hε hM]
    push Not at hfar'
    have hle : ‖x - z‖ ≤ ‖x - z‖ ^ (1 / 2 : ℝ) :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) hfar'.le (by norm_num)
    -- distances along the segment
    have hseg : segment ℝ x z ⊆ quadrant := convex_quadrant.segment_subset hx hz
    have hwx : ∀ w ∈ segment ℝ x z, ‖w - x‖ ≤ ‖x - z‖ := by
      rintro w ⟨a, b, ha, hb, hab, rfl⟩
      have e : a • x + b • z - x = b • (z - x) := by
        rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hwz : ∀ w ∈ segment ℝ x z, ‖w - z‖ ≤ ‖x - z‖ := by
      rintro w ⟨a, b, ha, hb, hab, rfl⟩
      have e : a • x + b • z - z = a • (x - z) := by
        rw [show b = 1 - a by linarith, sub_smul, one_smul, smul_sub]; abel
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    -- the mean value bound for `V`, seen from an endpoint `y` where `V` does not vanish
    have hmv : ∀ y : ℝ^2, (y = x ∨ y = z) → y ∈ quadrant → 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ R →
        |U y| * |V x - V z| ≤ 1600 * ε * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
      intro y hyxz hy hy2 hyR
      have hty : ∀ w ∈ segment ℝ x z, (1 + ‖y‖) / 2 ≤ 1 + ‖w‖ := by
        intro w hw
        have hwy : ‖w - y‖ ≤ ‖x - z‖ := by
          rcases hyxz with h | h
          · rw [h]; exact hwx w hw
          · rw [h]; exact hwz w hw
        have : ‖y‖ - ‖x - z‖ ≤ ‖w‖ := by
          have := norm_sub_norm_le y w
          rw [norm_sub_rev] at this
          linarith
        rcases le_total 1 ‖y‖ with h1 | h1 <;> linarith [norm_nonneg w]
      have hbound : ∀ w ∈ segment ℝ x z, ‖fderiv ℝ V w‖ ≤
          2 * M * (1 + ‖y‖) ^ (-(1 / 6) : ℝ) := by
        intro w hw
        have hw' := hty w hw
        have ht0 := one_add_norm_pos y
        have e1 : (1 + ‖w‖) ^ (-(1 / 6) : ℝ) ≤ ((1 + ‖y‖) / 2) ^ (-(1 / 6) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hw' (by norm_num)
        have e2 : ((1 + ‖y‖) / 2) ^ (-(1 / 6) : ℝ) ≤ 2 * (1 + ‖y‖) ^ (-(1 / 6) : ℝ) := by
          rw [Real.div_rpow ht0.le (by norm_num), div_eq_mul_inv]
          have h2 : ((2 : ℝ) ^ (-(1 / 6) : ℝ))⁻¹ ≤ 2 := by
            rw [← Real.rpow_neg (by norm_num), neg_neg]
            calc (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have := Real.rpow_nonneg ht0.le (-(1 / 6) : ℝ)
          nlinarith
        calc ‖fderiv ℝ V w‖ ≤ M * (1 + ‖w‖) ^ (-(1 / 6) : ℝ) :=
              (hV w (hseg hw)).norm_fderiv_le
          _ ≤ M * (2 * (1 + ‖y‖) ^ (-(1 / 6) : ℝ)) := by gcongr; exact e1.trans e2
          _ = 2 * M * (1 + ‖y‖) ^ (-(1 / 6) : ℝ) := by ring
      have hmvV := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hV w (hseg hw)).differentiableAt) hbound (left_mem_segment ℝ x z)
        (right_mem_segment ℝ x z)
      rw [Real.norm_eq_abs, norm_sub_rev z x, abs_sub_comm] at hmvV
      have ht0 := one_add_norm_pos y
      calc |U y| * |V x - V z| ≤ (800 * ε * (1 + ‖y‖) ^ (1 / 6 : ℝ)) *
            (2 * M * (1 + ‖y‖) ^ (-(1 / 6) : ℝ) * ‖x - z‖) :=
            mul_le_mul (hUle y hy hy2 (by linarith)) hmvV (abs_nonneg _) (by positivity)
        _ = 1600 * ε * M * ((1 + ‖y‖) ^ (1 / 6 : ℝ) * (1 + ‖y‖) ^ (-(1 / 6) : ℝ)) *
            ‖x - z‖ := by ring
        _ = 1600 * ε * M * ‖x - z‖ := by rw [← Real.rpow_add ht0]; norm_num
        _ ≤ 1600 * ε * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by gcongr
    -- the two-point bound of `U` between points where `V` does not vanish
    have hdU : 1 / 2 ≤ ‖x‖ → 1 / 2 ≤ ‖z‖ → ‖x‖ ≤ R → ‖z‖ ≤ R →
        |U x - U z| ≤ 4000 * ε * ‖x - z‖ ^ (1 / 2 : ℝ) := by
      intro hx2 hz2 hxR hzR
      by_cases h1 : 1 ≤ ‖x‖ ∧ 1 ≤ ‖z‖
      · calc |U x - U z| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
              hfar x hx z hz h1.1 h1.2 (by linarith) (by linarith)
          _ ≤ 4000 * ε * ‖x - z‖ ^ (1 / 2 : ℝ) := by nlinarith [mul_nonneg hε hpow]
      · have hxz := norm_sub_norm_le x z
        have hzx := norm_sub_norm_le z x
        rw [norm_sub_rev z x] at hzx
        have hboth : ‖x‖ ≤ 2 ∧ ‖z‖ ≤ 2 := by
          rw [not_and_or] at h1
          push Not at h1
          rcases h1 with h | h <;> constructor <;> linarith
        have hψx : holderWeight 0 x ≤ 2400 := by
          have h := (holderWeight_le_of_quarter_le 0 (by linarith : 1 / 4 ≤ ‖x‖)).1
          have ht : (1 + ‖x‖) ^ (1 / 6 : ℝ) ≤ 1 + ‖x‖ := by
            have := Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm x)
              (show (1 / 6 : ℝ) ≤ 1 by norm_num)
            rwa [Real.rpow_one] at this
          nlinarith
        have hψx0 : 0 ≤ holderWeight 0 x := (holderWeight_pos 0 (fun h ↦ by
          rw [h, norm_zero] at hx2; norm_num at hx2)).le
        have hsegq : ∀ w ∈ segment ℝ x z, 1 / 4 ≤ ‖w‖ := fun w hw ↦ by
          have := le_norm_of_mem_segment (by norm_num : (0 : ℝ) ≤ 1 / 2) hx hz hx2 hz2 hw
          linarith
        have hmvψ := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le
          (fun w hw ↦ (holderWeight_bounds 0 (fun h ↦ by
            have := hsegq w hw; rw [h, norm_zero] at this; norm_num at this)).1)
          (fun w hw ↦ (holderWeight_le_of_quarter_le 0 (hsegq w hw)).2)
          (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
        rw [Real.norm_eq_abs, norm_sub_rev z x, abs_sub_comm] at hmvψ
        have e : U x - U z = holderWeight 0 x * (D x - D z) +
            D z * (holderWeight 0 x - holderWeight 0 z) := by simp only [hU]; ring
        rw [e]
        calc |holderWeight 0 x * (D x - D z) + D z * (holderWeight 0 x - holderWeight 0 z)|
            ≤ holderWeight 0 x * |D x - D z| + |D z| * |holderWeight 0 x - holderWeight 0 z| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hψx0]
          _ ≤ 2400 * (ε * ‖x - z‖ ^ (1 / 2 : ℝ)) + ε * (1600 * ‖x - z‖) := by
              gcongr
              · exact hnear x hx z hz hboth.1 hboth.2
              · exact hD z hz (by linarith)
          _ ≤ 4000 * ε * ‖x - z‖ ^ (1 / 2 : ℝ) := by nlinarith [mul_nonneg hε hpow]
    by_cases hVx : V x = 0 <;> by_cases hVz : V z = 0
    · rw [hVx, hVz]; simp only [mul_zero, sub_zero, abs_zero]; positivity
    · obtain ⟨hz2, hzR⟩ := hsupp z hz hVz
      have e : U x * V x - U z * V z = U z * (V x - V z) := by rw [hVx]; ring
      rw [e, abs_mul (U z)]
      calc |U z| * |V x - V z| ≤ 1600 * ε * M * ‖x - z‖ ^ (1 / 2 : ℝ) :=
            hmv z (Or.inr rfl) hz hz2 hzR
        _ ≤ 6000 * ε * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
            nlinarith [mul_nonneg (mul_nonneg hε hM) hpow]
    · obtain ⟨hx2, hxR⟩ := hsupp x hx hVx
      have e : U x * V x - U z * V z = U x * (V x - V z) := by rw [hVz]; ring
      rw [e, abs_mul (U x)]
      calc |U x| * |V x - V z| ≤ 1600 * ε * M * ‖x - z‖ ^ (1 / 2 : ℝ) :=
            hmv x (Or.inl rfl) hx hx2 hxR
        _ ≤ 6000 * ε * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
            nlinarith [mul_nonneg (mul_nonneg hε hM) hpow]
    · obtain ⟨hx2, hxR⟩ := hsupp x hx hVx
      obtain ⟨hz2, hzR⟩ := hsupp z hz hVz
      have e : U x * V x - U z * V z = U x * (V x - V z) + V z * (U x - U z) := by ring
      rw [e]
      calc |U x * (V x - V z) + V z * (U x - U z)| ≤
            |U x| * |V x - V z| + |V z| * |U x - U z| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul (U x), abs_mul (V z)]
        _ ≤ 1600 * ε * M * ‖x - z‖ ^ (1 / 2 : ℝ) + M * (4000 * ε * ‖x - z‖ ^ (1 / 2 : ℝ)) :=
            add_le_add (hmv x (Or.inl rfl) hx hx2 hxR)
              (mul_le_mul (hVle z hz) (hdU hx2 hz2 hxR hzR) (abs_nonneg _) hM)
        _ ≤ 6000 * ε * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
            nlinarith [mul_nonneg (mul_nonneg hε hM) hpow]
  simpa only [hU] using hmain

/-! ### The terms of the far part -/

/-- **The far cutoff** `1 - ζ`, `ζ = radialCutoff (1/2)`: it has the point bounds
`(1, B ⟨x⟩^{-1})` everywhere and vanishes near the points of `|x| < 1/2`. -/
theorem exists_hasPointBounds_one_sub_radialCutoff : ∃ B, 0 ≤ B ∧ (∀ x : ℝ^2,
    PDE.HasPointBounds (fun y ↦ 1 - radialCutoff (1 / 2) y) x 1 (B * (1 + ‖x‖) ^ (-1 : ℝ))) ∧
    ∀ x : ℝ^2, ‖x‖ < 1 / 2 → (fun y ↦ 1 - radialCutoff (1 / 2) y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  obtain ⟨B₀, hB₀, h₀⟩ :=
    SobolevSpace.Approximation.exists_radialCutoff_derivative_bound (n := 2) [0]
  obtain ⟨B₁, hB₁, h₁⟩ :=
    SobolevSpace.Approximation.exists_radialCutoff_derivative_bound (n := 2) [1]
  refine ⟨8 * (B₀ + B₁), by positivity, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hζ : ContDiff ℝ 1 (radialCutoff (n := 2) (1 / 2)) :=
      SobolevSpace.Approximation.contDiff_radialCutoff _
    have hd : DifferentiableAt ℝ (fun y ↦ 1 - radialCutoff (n := 2) (1 / 2) y) x :=
      (differentiableAt_const _).sub (hζ.differentiable one_ne_zero x)
    refine ⟨hd, ?_, ?_⟩
    · obtain ⟨h0, h1⟩ := SobolevSpace.Approximation.radialCutoff_mem_Icc (n := 2) (1 / 2) x
      rw [abs_le]; constructor <;> linarith
    · rw [fderiv_const_sub, norm_neg]
      refine (norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      have ht0 := one_add_norm_pos x
      have hpow : 0 ≤ (1 + ‖x‖) ^ (-1 : ℝ) := Real.rpow_nonneg ht0.le _
      by_cases hx1 : ‖x‖ ≤ 1
      · have e0 : |(∂[0] (radialCutoff (n := 2) (1 / 2))) x| ≤ B₀ * (1 / 2 : ℝ)⁻¹ ^ 1 :=
          h₀ (1 / 2) (by norm_num) x
        have e1 : |(∂[1] (radialCutoff (n := 2) (1 / 2))) x| ≤ B₁ * (1 / 2 : ℝ)⁻¹ ^ 1 :=
          h₁ (1 / 2) (by norm_num) x
        have ht : 1 / 2 ≤ (1 + ‖x‖) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, le_inv_comm₀ (by norm_num) ht0]; linarith
        norm_num at e0 e1
        nlinarith
      · push Not at hx1
        have e0 : (∂[0] (radialCutoff (n := 2) (1 / 2))) x = 0 :=
          SobolevSpace.Approximation.radialCutoff_derivative_zero_outside [0] (by norm_num)
            (by linarith)
        have e1 : (∂[1] (radialCutoff (n := 2) (1 / 2))) x = 0 :=
          SobolevSpace.Approximation.radialCutoff_derivative_zero_outside [1] (by norm_num)
            (by linarith)
        rw [e0, e1, abs_zero, add_zero]
        positivity
  · filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
    rw [SobolevSpace.Approximation.radialCutoff_eq_one (by norm_num)
      (mem_ball_zero_iff.1 hy).le, sub_self]

/-- Point bounds of an inverse: `(m⁻¹, d / m²)` where `f ≥ m > 0`. -/
private theorem hasPointBounds_inv {f : ℝ^2 → ℝ} {x : ℝ^2} {v d m : ℝ}
    (h : PDE.HasPointBounds f x v d) (hm : 0 < m) (hfm : m ≤ f x) :
    PDE.HasPointBounds (fun y ↦ (f y)⁻¹) x m⁻¹ (d / m ^ 2) := by
  have hf0 : 0 < f x := hm.trans_le hfm
  have hD : HasFDerivAt (fun y ↦ (f y)⁻¹) ((-(f x ^ 2)⁻¹) • fderiv ℝ f x) x :=
    (hasDerivAt_inv hf0.ne').comp_hasFDerivAt x h.differentiableAt.hasFDerivAt
  refine ⟨hD.differentiableAt, ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.2 hf0)]; exact inv_anti₀ hm hfm
  · rw [hD.fderiv, norm_smul, norm_neg, norm_inv, Real.norm_eq_abs,
      abs_of_pos (pow_pos hf0 2)]
    calc (f x ^ 2)⁻¹ * ‖fderiv ℝ f x‖ ≤ (m ^ 2)⁻¹ * d :=
          mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le hfm 2))
            h.norm_fderiv_le (norm_nonneg _) (by positivity)
      _ = d / m ^ 2 := by ring

/-- `t^b * t^c = t^(b + c)` for `t > 0`. -/
private theorem rpow_mul_rpow {t : ℝ} (ht : 0 < t) (b c : ℝ) : t ^ b * t ^ c = t ^ (b + c) :=
  (Real.rpow_add ht b c).symm

/-- `t^b t^c ≤ t^e` for `t ≥ 1` and `b + c ≤ e`. -/
private theorem rpow_mul_rpow_le {t b c e : ℝ} (ht : 1 ≤ t) (h : b + c ≤ e) :
    t ^ b * t ^ c ≤ t ^ e := by
  rw [rpow_mul_rpow (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le ht h

/-- **A term without a derivative of the velocity difference**: `(1 - ζ) v g` with a factor `v`
with the point bounds `(V₀ ⟨x⟩^p, V₀ ⟨x⟩^{p-1})` on the quadrant inside `|x| ≤ R + 1` and a profile
factor `g` with the point bounds `(G ⟨x⟩^a, G ⟨x⟩^{a-1})` on the open upper half-plane, vanishing
beyond `R`, `0 ≤ p`, `p + a ≤ -eᵢ`; the axis factor comes from `v` or from the vanishing of `g`
at the foot. -/
theorem isComponentBounded_far_smoothTerm {ν : ℝ} (hν : 2 ≤ ν) (i : Fin 3) {B : ℝ}
    (hB : 0 ≤ B)
    (hη : ∀ x : ℝ^2, PDE.HasPointBounds (fun y ↦ 1 - radialCutoff (1 / 2) y) x 1
      (B * (1 + ‖x‖) ^ (-1 : ℝ)))
    (hη0 : ∀ x : ℝ^2, ‖x‖ < 1 / 2 → (fun y ↦ 1 - radialCutoff (1 / 2) y) =ᶠ[𝓝 x] fun _ ↦ 0)
    {v g : ℝ^2 → ℝ} {V₀ G p a R : ℝ} (hV₀ : 0 ≤ V₀) (hG : 0 ≤ G) (hp : 0 ≤ p) (ha : -2 ≤ a)
    (hpa : p + a ≤ -envelopeExponent i)
    (hv : ∀ x ∈ quadrant, ‖x‖ ≤ R + 1 →
      PDE.HasPointBounds v x (V₀ * (1 + ‖x‖) ^ p) (V₀ * (1 + ‖x‖) ^ (p - 1)))
    (hg : ∀ x ∈ upperHalfPlane,
      PDE.HasPointBounds g x (G * (1 + ‖x‖) ^ a) (G * (1 + ‖x‖) ^ (a - 1)))
    (hg0 : ∀ x : ℝ^2, R < ‖x‖ → g =ᶠ[𝓝 x] fun _ ↦ 0)
    (haxis : ∀ x ∈ quadrant, (i ≠ 2 ∨ ‖x‖ < ν / 2) → 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ R →
      |v x| ≤ V₀ * x 0 * (1 + ‖x‖) ^ (p - 1) ∨ g (EuclideanSpace.single 1 (x 1)) = 0) :
    IsComponentBounded ν i (fun y ↦ (1 - radialCutoff (1 / 2) y) * (v y * g y))
      ((48 + 576 * holderGapBound i) * (8 * (2 + B) * V₀ * G)) := by
  have he0 : 0 ≤ envelopeExponent i := by
    fin_cases i <;> norm_num [envelopeExponent, growExponent]
  have ha1 : a ≤ 1 := by linarith
  set A := 8 * (2 + B) * V₀ * G with hAdef
  have hA : 0 ≤ A := by positivity
  have hVG : 0 ≤ V₀ * G := mul_nonneg hV₀ hG
  have hA8 : 8 * (V₀ * G) ≤ A := by rw [hAdef]; nlinarith
  set T : ℝ^2 → ℝ := fun y ↦ (1 - radialCutoff (1 / 2) y) * (v y * g y) with hT
  have hTx : ∀ x : ℝ^2, |T x| ≤ |v x| * |g x| := fun x ↦ by
    simp only [hT, abs_mul]
    exact mul_le_of_le_one_left (by positivity) (hη x).abs_le
  refine isComponentBounded_far_of_pointBounds hν i hA (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) (fun x hx hi ↦ ?_)
  · -- the point bounds
    have ht0 := one_add_norm_pos x
    have ht1 := one_le_one_add_norm x
    by_cases hxR : ‖x‖ ≤ R + 1
    · refine ((hη x).mul ((hv x hx hxR).mul (hg x hx.2))).mono ?_ ?_
      · have e : V₀ * (1 + ‖x‖) ^ p * (G * (1 + ‖x‖) ^ a) =
            V₀ * G * ((1 + ‖x‖) ^ p * (1 + ‖x‖) ^ a) := by ring
        rw [one_mul, e]
        calc V₀ * G * ((1 + ‖x‖) ^ p * (1 + ‖x‖) ^ a) ≤ V₀ * G * (1 + ‖x‖) ^ (1 / 3 : ℝ) := by
              gcongr; exact rpow_mul_rpow_le ht1 (by linarith)
          _ ≤ A * (1 + ‖x‖) ^ (1 / 3 : ℝ) := by gcongr; linarith
      · have e : 1 * (V₀ * (1 + ‖x‖) ^ p * (G * (1 + ‖x‖) ^ (a - 1)) +
            G * (1 + ‖x‖) ^ a * (V₀ * (1 + ‖x‖) ^ (p - 1))) +
            V₀ * (1 + ‖x‖) ^ p * (G * (1 + ‖x‖) ^ a) * (B * (1 + ‖x‖) ^ (-1 : ℝ)) =
            V₀ * G * ((1 + ‖x‖) ^ p * (1 + ‖x‖) ^ (a - 1)) +
              V₀ * G * ((1 + ‖x‖) ^ a * (1 + ‖x‖) ^ (p - 1)) +
              B * (V₀ * G) * ((1 + ‖x‖) ^ p * (1 + ‖x‖) ^ a * (1 + ‖x‖) ^ (-1 : ℝ)) := by
          ring
        have e1 := rpow_mul_rpow_le ht1 (show p + (a - 1) ≤ -(2 / 3) by linarith)
        have e2 := rpow_mul_rpow_le ht1 (show a + (p - 1) ≤ -(2 / 3) by linarith)
        have e3 : (1 + ‖x‖) ^ p * (1 + ‖x‖) ^ a * (1 + ‖x‖) ^ (-1 : ℝ) ≤
            (1 + ‖x‖) ^ (-(2 / 3) : ℝ) := by
          rw [rpow_mul_rpow ht0]
          exact rpow_mul_rpow_le ht1 (by linarith)
        rw [e]
        have hpw : 0 ≤ (1 + ‖x‖) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg ht0.le _
        calc _ ≤ V₀ * G * (1 + ‖x‖) ^ (-(2 / 3) : ℝ) + V₀ * G * (1 + ‖x‖) ^ (-(2 / 3) : ℝ) +
              B * (V₀ * G) * (1 + ‖x‖) ^ (-(2 / 3) : ℝ) := by gcongr
          _ = (2 + B) * (V₀ * G) * (1 + ‖x‖) ^ (-(2 / 3) : ℝ) := by ring
          _ ≤ A * (1 + ‖x‖) ^ (-(2 / 3) : ℝ) := by
              gcongr; rw [hAdef]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + B) hVG]
    · push Not at hxR
      have hz : T =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hg0 x (by linarith)] with y hy
        simp only [hT, hy, mul_zero]
      exact (PDE.HasPointBounds.of_eventuallyEq_zero hz).mono
        (mul_nonneg hA (Real.rpow_nonneg ht0.le _)) (mul_nonneg hA (Real.rpow_nonneg ht0.le _))
  · -- the vanishing near the origin
    filter_upwards [hη0 x hx] with y hy
    simp only [hT, hy, zero_mul]
  · -- the decay
    have ht1 := one_le_one_add_norm x
    by_cases hxR : ‖x‖ ≤ R + 1
    · have hb := hv x hx hxR
      have hgb := hg x hx.2
      calc |T x| ≤ |v x| * |g x| := hTx x
        _ ≤ (V₀ * (1 + ‖x‖) ^ p) * (G * (1 + ‖x‖) ^ a) :=
            mul_le_mul hb.abs_le hgb.abs_le (abs_nonneg _) hb.value_nonneg
        _ = V₀ * G * ((1 + ‖x‖) ^ p * (1 + ‖x‖) ^ a) := by ring
        _ ≤ V₀ * G * (1 + ‖x‖) ^ (-envelopeExponent i) := by
            gcongr; exact rpow_mul_rpow_le ht1 hpa
        _ ≤ A * (1 + ‖x‖) ^ (-envelopeExponent i) := by gcongr; linarith
    · push Not at hxR
      have : T x = 0 := by
        simp only [hT, (hg0 x (by linarith)).self_of_nhds, mul_zero]
      rw [this, abs_zero]; exact mul_nonneg hA (Real.rpow_nonneg (one_add_norm_pos x).le _)
  · -- the axis factor
    have ht0 := one_add_norm_pos x
    have ht1 := one_le_one_add_norm x
    have hx0t : x 0 ≤ 1 + ‖x‖ :=
      (le_abs_self _).trans ((abs_apply_le_norm x 0).trans (by linarith))
    by_cases hx2 : ‖x‖ < 1 / 2
    · have : T x = 0 := by
        simp only [hT, (hη0 x hx2).self_of_nhds, zero_mul]
      rw [this, abs_zero]; exact mul_nonneg hA (Real.rpow_nonneg hx.1.le _)
    push Not at hx2
    by_cases hxR : ‖x‖ ≤ R
    · have hb := hv x hx (by linarith)
      have hgb := hg x hx.2
      have hsq := mul_rpow_le_sqrt hx.1 hx0t ht1 (show p + a ≤ 1 / 2 by linarith)
      rcases haxis x hx hi hx2 hxR with hvx | hfoot
      · calc |T x| ≤ |v x| * |g x| := hTx x
          _ ≤ (V₀ * x 0 * (1 + ‖x‖) ^ (p - 1)) * (G * (1 + ‖x‖) ^ a) :=
              mul_le_mul hvx hgb.abs_le (abs_nonneg _)
                (mul_nonneg (mul_nonneg hV₀ hx.1.le) (Real.rpow_nonneg ht0.le _))
          _ = V₀ * G * (x 0 * ((1 + ‖x‖) ^ (p - 1) * (1 + ‖x‖) ^ a)) := by ring
          _ = V₀ * G * (x 0 * (1 + ‖x‖) ^ (p + a - 1)) := by
              rw [rpow_mul_rpow ht0]; congr 3; ring
          _ ≤ V₀ * G * x 0 ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hsq hVG
          _ ≤ A * x 0 ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx.1.le _)
      · have hga := abs_le_mul_of_foot_of_pointBounds hG ha ha1 hg hx hx2 hfoot
        calc |T x| ≤ |v x| * |g x| := hTx x
          _ ≤ (V₀ * (1 + ‖x‖) ^ p) * (8 * G * x 0 * (1 + ‖x‖) ^ (a - 1)) :=
              mul_le_mul hb.abs_le hga (abs_nonneg _) hb.value_nonneg
          _ = 8 * (V₀ * G) * (x 0 * ((1 + ‖x‖) ^ p * (1 + ‖x‖) ^ (a - 1))) := by ring
          _ = 8 * (V₀ * G) * (x 0 * (1 + ‖x‖) ^ (p + a - 1)) := by
              rw [rpow_mul_rpow ht0]; congr 3; ring
          _ ≤ 8 * (V₀ * G) * x 0 ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ ≤ A * x 0 ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hA8 (Real.rpow_nonneg hx.1.le _)
    · push Not at hxR
      have : T x = 0 := by
        simp only [hT, (hg0 x hxR).self_of_nhds, mul_zero]
      rw [this, abs_zero]; exact mul_nonneg hA (Real.rpow_nonneg hx.1.le _)

/-- The ratio of Hölder weights away from the origin: for `|x| ≥ 1/2` the function `ψᵢ/ψ₁` has
the point bounds `(4000 ⟨x⟩^{1/3}, 4 × 10⁷ ⟨x⟩^{1/2})`. -/
private theorem hasPointBounds_holderWeight_div (i : Fin 3) {x : ℝ^2} (hx : 1 / 2 ≤ ‖x‖) :
    PDE.HasPointBounds (fun y ↦ holderWeight i y * (holderWeight 0 y)⁻¹) x
      (4000 * (1 + ‖x‖) ^ (1 / 3 : ℝ)) (40000000 * (1 + ‖x‖) ^ (1 / 2 : ℝ)) := by
  have hne : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx; norm_num at hx
  have hr0 : 0 < ‖x‖ := by linarith
  have hq : 1 / 4 ≤ ‖x‖ := by linarith
  set t := 1 + ‖x‖ with ht
  have ht0 : 0 < t := one_add_norm_pos x
  have ht1 : 1 ≤ t := one_le_one_add_norm x
  have hψ : ∀ j : Fin 3, PDE.HasPointBounds (holderWeight j) x (800 * t ^ (1 / 6 : ℝ)) 1600 :=
    fun j ↦ ⟨(holderWeight_bounds j hne).1, by
      rw [abs_of_pos (holderWeight_pos j hne)]; exact (holderWeight_le_of_quarter_le j hq).1,
      (holderWeight_le_of_quarter_le j hq).2⟩
  set m := t ^ (-(1 / 6) : ℝ) / 5 with hm
  have hm0 : 0 < m := by positivity
  have hmψ : m ≤ holderWeight 0 x := by
    have e : t ^ (-(1 / 6) : ℝ) ≤ ‖x‖ ^ (-(1 / 6) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hr0 (by rw [ht]; linarith) (by norm_num)
    calc m ≤ ‖x‖ ^ (-(1 / 6) : ℝ) / 5 := by rw [hm]; gcongr
      _ ≤ holderWeight 0 x := rpow_le_holderWeight_zero x
  have hinv := hasPointBounds_inv (hψ 0) hm0 hmψ
  have em : m⁻¹ = 5 * t ^ (1 / 6 : ℝ) := by
    rw [hm, Real.rpow_neg ht0.le]; field_simp
  have em2 : 1600 / m ^ 2 = 40000 * t ^ (1 / 3 : ℝ) := by
    have e : m ^ 2 = t ^ (-(1 / 3) : ℝ) / 25 := by
      rw [hm, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
    rw [e, Real.rpow_neg ht0.le]; field_simp; ring
  rw [em, em2] at hinv
  refine ((hψ i).mul hinv).mono ?_ ?_
  · rw [show 800 * t ^ (1 / 6 : ℝ) * (5 * t ^ (1 / 6 : ℝ)) =
        4000 * (t ^ (1 / 6 : ℝ) * t ^ (1 / 6 : ℝ)) by ring, rpow_mul_rpow ht0]
    norm_num
  · have e1 : t ^ (1 / 6 : ℝ) * t ^ (1 / 3 : ℝ) = t ^ (1 / 2 : ℝ) := by
      rw [rpow_mul_rpow ht0]; norm_num
    have e2 : t ^ (1 / 6 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    calc 800 * t ^ (1 / 6 : ℝ) * (40000 * t ^ (1 / 3 : ℝ)) + 5 * t ^ (1 / 6 : ℝ) * 1600 =
          32000000 * (t ^ (1 / 6 : ℝ) * t ^ (1 / 3 : ℝ)) + 8000 * t ^ (1 / 6 : ℝ) := by ring
      _ ≤ 32000000 * t ^ (1 / 2 : ℝ) + 8000 * t ^ (1 / 2 : ℝ) := by rw [e1]; gcongr
      _ ≤ 40000000 * t ^ (1 / 2 : ℝ) := by nlinarith [Real.rpow_nonneg ht0.le (1 / 2 : ℝ)]

/-- **A term with a gradient of the velocity difference**: `(1 - ζ) D g` with `D` bounded by `ε`
inside `|x| ≤ R + 1` with the far and near two-point bounds of `IsVelocityHolderClose`, and a
profile factor `g` with the point bounds `(G ⟨x⟩^a, G ⟨x⟩^{a-1})`, `a ≤ -2/3`, vanishing beyond
`R`; the axis factor comes from `|D| ≤ ε x₀^{1/2} ⟨x⟩^{1/6}` or from the vanishing of `g` at the
foot. The Hölder bound of `ψᵢ (1 - ζ) D g = [ψ₁ D] [(1 - ζ)(ψᵢ/ψ₁) g]` is
`abs_holderWeight_mul_sub_le_of_far_near`. -/
theorem isComponentBounded_far_roughTerm {ν : ℝ} (hν : 2 ≤ ν) (i : Fin 3) {B : ℝ}
    (hB : 0 ≤ B)
    (hη : ∀ x : ℝ^2, PDE.HasPointBounds (fun y ↦ 1 - radialCutoff (1 / 2) y) x 1
      (B * (1 + ‖x‖) ^ (-1 : ℝ)))
    (hη0 : ∀ x : ℝ^2, ‖x‖ < 1 / 2 → (fun y ↦ 1 - radialCutoff (1 / 2) y) =ᶠ[𝓝 x] fun _ ↦ 0)
    {D g : ℝ^2 → ℝ} {ε G a R : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G) (ha : -2 ≤ a)
    (ha' : a ≤ -(2 / 3))
    (hD : ∀ x ∈ quadrant, ‖x‖ ≤ R + 1 → |D x| ≤ ε)
    (hfar : ∀ x ∈ quadrant, ∀ z ∈ quadrant, 1 ≤ ‖x‖ → 1 ≤ ‖z‖ → ‖x‖ ≤ R + 1 → ‖z‖ ≤ R + 1 →
      |holderWeight 0 x * D x - holderWeight 0 z * D z| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hnear : ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
      |D x - D z| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hg : ∀ x ∈ upperHalfPlane,
      PDE.HasPointBounds g x (G * (1 + ‖x‖) ^ a) (G * (1 + ‖x‖) ^ (a - 1)))
    (hg0 : ∀ x : ℝ^2, R < ‖x‖ → g x = 0)
    (haxis : ∀ x ∈ quadrant, (i ≠ 2 ∨ ‖x‖ < ν / 2) → 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ R →
      |D x| ≤ ε * x 0 ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 6 : ℝ) ∨
        g (EuclideanSpace.single 1 (x 1)) = 0) :
    IsComponentBounded ν i (fun y ↦ (1 - radialCutoff (1 / 2) y) * (D y * g y))
      (48 * (8 * ε * G) + holderGapBound i * (6000 * ε * (100000000 * (1 + B) * G))) := by
  have he : envelopeExponent i ≤ 2 / 3 := by
    fin_cases i <;> norm_num [envelopeExponent, growExponent]
  have ha1 : a ≤ 1 := by linarith
  set M := 100000000 * (1 + B) * G with hMdef
  have hM : 0 ≤ M := by positivity
  set T : ℝ^2 → ℝ := fun y ↦ (1 - radialCutoff (1 / 2) y) * (D y * g y) with hT
  have hTx : ∀ x : ℝ^2, |T x| ≤ |D x| * |g x| := fun x ↦ by
    simp only [hT, abs_mul]
    exact mul_le_of_le_one_left (by positivity) (hη x).abs_le
  have hεG : 0 ≤ ε * G := mul_nonneg hε hG
  -- the second factor of the product
  set V : ℝ^2 → ℝ := fun y ↦ (1 - radialCutoff (1 / 2) y) *
    (holderWeight i y * (holderWeight 0 y)⁻¹ * g y) with hV
  have hV0 : ∀ x ∈ quadrant, ‖x‖ < 1 / 2 ∨ R < ‖x‖ → V x = 0 := by
    intro x _ hxx
    rcases hxx with h | h
    · simp only [hV, (hη0 x h).self_of_nhds, zero_mul]
    · simp only [hV, hg0 x h, mul_zero]
  have hVb : ∀ x ∈ quadrant, PDE.HasPointBounds V x (M * (1 + ‖x‖) ^ (-(1 / 6) : ℝ))
      (M * (1 + ‖x‖) ^ (-(1 / 6) : ℝ)) := by
    intro x hx
    have ht0 := one_add_norm_pos x
    have ht1 := one_le_one_add_norm x
    have hpw : 0 ≤ (1 + ‖x‖) ^ (-(1 / 6) : ℝ) := Real.rpow_nonneg ht0.le _
    by_cases hx2 : ‖x‖ < 1 / 2
    · have hz : V =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hη0 x hx2] with y hy
        simp only [hV, hy, zero_mul]
      exact (PDE.HasPointBounds.of_eventuallyEq_zero hz).mono (mul_nonneg hM hpw)
        (mul_nonneg hM hpw)
    push Not at hx2
    refine ((hη x).mul ((hasPointBounds_holderWeight_div i hx2).mul (hg x hx.2))).mono ?_ ?_
    · rw [one_mul]
      calc 4000 * (1 + ‖x‖) ^ (1 / 3 : ℝ) * (G * (1 + ‖x‖) ^ a) =
            4000 * G * ((1 + ‖x‖) ^ (1 / 3 : ℝ) * (1 + ‖x‖) ^ a) := by ring
        _ ≤ 4000 * G * (1 + ‖x‖) ^ (-(1 / 6) : ℝ) := by
            gcongr; exact rpow_mul_rpow_le ht1 (by linarith)
        _ ≤ M * (1 + ‖x‖) ^ (-(1 / 6) : ℝ) := by
            gcongr; rw [hMdef]; nlinarith
    · have e1 := rpow_mul_rpow_le ht1 (show (1 / 3 : ℝ) + (a - 1) ≤ -(1 / 6) by linarith)
      have e2 := rpow_mul_rpow_le ht1 (show a + (1 / 2 : ℝ) ≤ -(1 / 6) by linarith)
      have e3 : (1 + ‖x‖) ^ (1 / 3 : ℝ) * (1 + ‖x‖) ^ a * (1 + ‖x‖) ^ (-1 : ℝ) ≤
          (1 + ‖x‖) ^ (-(1 / 6) : ℝ) := by
        rw [rpow_mul_rpow ht0]
        exact rpow_mul_rpow_le ht1 (by linarith)
      calc 1 * (4000 * (1 + ‖x‖) ^ (1 / 3 : ℝ) * (G * (1 + ‖x‖) ^ (a - 1)) +
            G * (1 + ‖x‖) ^ a * (40000000 * (1 + ‖x‖) ^ (1 / 2 : ℝ))) +
            4000 * (1 + ‖x‖) ^ (1 / 3 : ℝ) * (G * (1 + ‖x‖) ^ a) *
              (B * (1 + ‖x‖) ^ (-1 : ℝ)) =
            4000 * G * ((1 + ‖x‖) ^ (1 / 3 : ℝ) * (1 + ‖x‖) ^ (a - 1)) +
              40000000 * G * ((1 + ‖x‖) ^ a * (1 + ‖x‖) ^ (1 / 2 : ℝ)) +
              4000 * B * G * ((1 + ‖x‖) ^ (1 / 3 : ℝ) * (1 + ‖x‖) ^ a *
                (1 + ‖x‖) ^ (-1 : ℝ)) := by ring
        _ ≤ 4000 * G * (1 + ‖x‖) ^ (-(1 / 6) : ℝ) +
              40000000 * G * (1 + ‖x‖) ^ (-(1 / 6) : ℝ) +
              4000 * B * G * (1 + ‖x‖) ^ (-(1 / 6) : ℝ) := by gcongr
        _ ≤ M * (1 + ‖x‖) ^ (-(1 / 6) : ℝ) := by
            rw [hMdef]
            nlinarith [mul_nonneg (mul_nonneg hB hG) hpw, mul_nonneg hG hpw]
  -- the product form of the weighted term
  have hprod : ∀ x ∈ quadrant, T x * holderWeight i x = holderWeight 0 x * D x * V x := by
    intro x hx
    have hne : x ≠ 0 := fun h ↦ by have := hx.1; rw [h] at this; simp at this
    have hψ0 : holderWeight 0 x ≠ 0 := (holderWeight_pos 0 hne).ne'
    simp only [hT, hV]
    field_simp
  refine isComponentBounded_far_of_holder hν i (A := 8 * ε * G) (by positivity)
    (by positivity) (fun x _ hx2 ↦ ?_) (fun x hx ↦ ?_) (fun x hx hi ↦ ?_)
    (fun x hx z hz ↦ ?_)
  · simp only [hT, (hη0 x hx2).self_of_nhds, zero_mul]
  · -- the decay
    have ht0 := one_add_norm_pos x
    have ht1 := one_le_one_add_norm x
    by_cases hxR : ‖x‖ ≤ R
    · calc |T x| ≤ |D x| * |g x| := hTx x
        _ ≤ ε * (G * (1 + ‖x‖) ^ a) := mul_le_mul (hD x hx (by linarith)) (hg x hx.2).abs_le
            (abs_nonneg _) hε
        _ ≤ ε * (G * (1 + ‖x‖) ^ (-envelopeExponent i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) hG) hε
        _ ≤ 8 * ε * G * (1 + ‖x‖) ^ (-envelopeExponent i) := by
            nlinarith [mul_nonneg hεG (Real.rpow_nonneg ht0.le (-envelopeExponent i))]
    · push Not at hxR
      simp only [hT, hg0 x hxR, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg ht0.le _)
  · -- the axis factor
    have ht0 := one_add_norm_pos x
    have ht1 := one_le_one_add_norm x
    have hx0t : x 0 ≤ 1 + ‖x‖ :=
      (le_abs_self _).trans ((abs_apply_le_norm x 0).trans (by linarith))
    have hs0 : 0 ≤ x 0 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx.1.le _
    by_cases hx2 : ‖x‖ < 1 / 2
    · simp only [hT, (hη0 x hx2).self_of_nhds, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) hs0
    push Not at hx2
    by_cases hxR : ‖x‖ ≤ R
    · have hgb := hg x hx.2
      rcases haxis x hx hi hx2 hxR with hDx | hfoot
      · have e : (1 + ‖x‖) ^ (1 / 6 : ℝ) * (1 + ‖x‖) ^ a ≤ 1 := by
          rw [rpow_mul_rpow ht0]
          exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
        calc |T x| ≤ |D x| * |g x| := hTx x
          _ ≤ (ε * x 0 ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 6 : ℝ)) * (G * (1 + ‖x‖) ^ a) :=
              mul_le_mul hDx hgb.abs_le (abs_nonneg _)
                (mul_nonneg (mul_nonneg hε hs0) (Real.rpow_nonneg ht0.le _))
          _ = ε * G * x 0 ^ (1 / 2 : ℝ) * ((1 + ‖x‖) ^ (1 / 6 : ℝ) * (1 + ‖x‖) ^ a) := by ring
          _ ≤ ε * G * x 0 ^ (1 / 2 : ℝ) * 1 := by
              gcongr
          _ ≤ 8 * ε * G * x 0 ^ (1 / 2 : ℝ) := by nlinarith [mul_nonneg hεG hs0]
      · have hga := abs_le_mul_of_foot_of_pointBounds hG ha ha1 hg hx hx2 hfoot
        have hsq := mul_rpow_le_sqrt hx.1 hx0t ht1 (show a ≤ 1 / 2 by linarith)
        calc |T x| ≤ |D x| * |g x| := hTx x
          _ ≤ ε * (8 * G * x 0 * (1 + ‖x‖) ^ (a - 1)) :=
              mul_le_mul (hD x hx (by linarith)) hga (abs_nonneg _) hε
          _ = 8 * ε * G * (x 0 * (1 + ‖x‖) ^ (a - 1)) := by ring
          _ ≤ 8 * ε * G * x 0 ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hsq (by positivity)
    · push Not at hxR
      simp only [hT, hg0 x hxR, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) hs0
  · -- the Hölder bound
    rw [hprod x hx, hprod z hz]
    exact abs_holderWeight_mul_sub_le_of_far_near hε hM hD hfar hnear hV0 hVb hx hz


end Euler.BoundaryBlowup
