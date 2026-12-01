/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.RescaledVelocityExpansion
public import PDE.Fluid.Incompressible.HalfPlane.WeightedHessianHolder
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Bounds for the increments of the velocity remainder near the origin

## Motivation

The Hölder form of the comparison of the 3D velocity with the planar velocity near the origin
needs the increments of the difference of the velocity gradients between two close points, with
a gain in the distance to the origin. Which bounds of the pieces of this difference give it?
(step 2 of the Euler outline, the comparison of the velocities near the origin; question
`bb-steps`)

## The idea

The module collects the ingredients of
`exists_rescaledVelocity_sub_planarStreamVelocity_increment`:

* the Hessian of the potential of an `X₁` source has increments `O(M |x|^{3/2} |x - z|^{1/2})`
  for `32 |x - z| ≤ |x| ≤ 1` (Part I, Lemma 6.12 with the quartic polynomial restored);
* the inverse integrating factor `r^{-1/2}` and its increments on the half disc;
* the increments of the Hessian of the correction profile;
* the algebra of the increments of the four velocity-gradient entries, in which the linear parts
  of the near stream cancel against the strain mode and the vertical quadratic term.

## Main results

* `exists_abs_hessian_quadrantPotential_sub_le`:
  `|D²Ψ(x) - D²Ψ(z)| ≤ C M |x|^{3/2} |x - z|^{1/2}` for `|x| ≤ 1`, `32 |x - z| ≤ |x|` in the open
  upper half-plane, `Ψ = quadrantPotential Ω` (all `X₁` sources; `C` is not computed).
* `inverseFactor_near`, `inverseFactor_sub_near`: the bounds of `w = r^{-1/2}` and of its
  increments for `c ≤ 1/8` on the half disc (all such scales and points).
* `abs_hessian_correctionProfile_sub_le`, `abs_quarticHessian_sub_le`: the increments of the
  Hessians of the correction profile and of the quartic polynomial.
* `abs_increment_strain_le`, `abs_increment_diag_le`, `abs_increment_quartic_le`: the algebra of
  the increments of the velocity-gradient entries (real inequalities).
* `abs_mul_sub_mul_le_of_le`, `le_rpow_half_mul_rpow_half`, `rpow_three_halves_le_rpow_half`,
  `mul_le_rpow_mul_rpow_of_le`: elementary inequalities for increments of products and for half
  powers.

## Relations

The general weighted estimate is `IncompressibleFlow.exists_abs_hessian_sub_quartic_sub_le` of
PDEAtlas, the coefficients are bounded by `abs_coefficients_le` (`HessianExpansion.lean`), and
the correction profile is that of `Localized/CorrectionProfile.lean`.
`RescaledVelocityIncrement.lean` uses these bounds for the increment estimate.
`Stability/FiniteRankVelocityStrain.lean` uses the Hessian increments for the remainder, and
`Stability/VelocityTermIncrement.lean` and `Stability/FiniteRankVelocityNear.lean` use the
elementary inequalities.

## What stays open

Nothing in this module.
-/

@[expose] public noncomputable section

open Set Filter Metric IncompressibleFlow Boussinesq Boussinesq.BoundaryBlowup GreenFunction
open scoped Topology

open PDE (partialDeriv_const_smul partialDeriv_sub)

open PDE (partialDeriv_const)

open PDE (partialDeriv_coord)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-! ### The Hessian increments of the potential of an `X₁` source -/

/-- `r^{3/2} ≤ r^{1/2}` for `0 ≤ r ≤ 1`. -/
theorem rpow_three_halves_le_rpow_half {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ (3 / 2 : ℝ) ≤ r ^ (1 / 2 : ℝ) := by
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
  · exact Real.rpow_le_rpow_of_exponent_ge h0 hr1 (by norm_num)

/-- `t ≤ r^{1/2} t^{1/2}` for `0 ≤ t ≤ r`. -/
theorem le_rpow_half_mul_rpow_half {r t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) :
    t ≤ r ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
  have e : t = t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add' ht (by norm_num)]; norm_num
  calc t = t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := e
    _ ≤ r ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht htr (by norm_num))
          (Real.rpow_nonneg ht _)

/-- `|x| |x - z| ≤ |x|^{3/2} |x - z|^{1/2}` for `|x - z| ≤ |x|`. -/
theorem mul_le_rpow_mul_rpow_of_le {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (htr : t ≤ r) :
    r * t ≤ r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
  have e1 : r ^ (3 / 2 : ℝ) = r * r ^ (1 / 2 : ℝ) := by
    rcases hr.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h, Real.rpow_one]
  have e2 : t = t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add' ht (by norm_num)]; norm_num
  have h3 : t ^ (1 / 2 : ℝ) ≤ r ^ (1 / 2 : ℝ) := Real.rpow_le_rpow ht htr (by norm_num)
  have h4 : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht _
  calc r * t = r * t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by rw [mul_assoc, ← e2]
    _ ≤ r * r ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hr) h4
    _ = r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by rw [e1]

/-- The increments of the quadratic Hessian of the quartic polynomial `(x₀³x₁ - x₀x₁³)/6`:
`|∂ₖ∂ₗG(x) - ∂ₖ∂ₗG(z)| ≤ 3 |x| |x - z|` for `|z| ≤ 2 |x|`. -/
theorem abs_quarticHessian_sub_le (k l : Fin 2) {x z : ℝ^2} (hz : ‖z‖ ≤ 2 * ‖x‖) :
    |quarticHessian k l x - quarticHessian k l z| ≤ 3 * ‖x‖ * ‖x - z‖ := by
  have h0 : |x 0 - z 0| ≤ ‖x - z‖ := by simpa using PiLp.norm_apply_le (x - z) 0
  have h1 : |x 1 - z 1| ≤ ‖x - z‖ := by simpa using PiLp.norm_apply_le (x - z) 1
  have hx0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
  have hx1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
  have hz0 : |z 0| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 0
  have hz1 : |z 1| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 1
  have ht := norm_nonneg (x - z)
  have hxn := norm_nonneg x
  -- the product `x₀ x₁`
  have hp : |x 0 * x 1 - z 0 * z 1| ≤ 3 * ‖x‖ * ‖x - z‖ := by
    have e : x 0 * x 1 - z 0 * z 1 = x 0 * (x 1 - z 1) + z 1 * (x 0 - z 0) := by ring
    rw [e]
    calc _ ≤ |x 0| * |x 1 - z 1| + |z 1| * |x 0 - z 0| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖x‖ * ‖x - z‖ + (2 * ‖x‖) * ‖x - z‖ :=
          add_le_add (mul_le_mul hx0 h1 (abs_nonneg _) hxn)
            (mul_le_mul (hz1.trans hz) h0 (abs_nonneg _) (by positivity))
      _ = 3 * ‖x‖ * ‖x - z‖ := by ring
  have hsq : ∀ i : Fin 2, |x i ^ 2 - z i ^ 2| ≤ 3 * ‖x‖ * ‖x - z‖ := fun i ↦ by
    have hi : |x i - z i| ≤ ‖x - z‖ := by simpa using PiLp.norm_apply_le (x - z) i
    have hxi : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    have hzi : |z i| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z i
    have e : x i ^ 2 - z i ^ 2 = (x i - z i) * (x i + z i) := by ring
    rw [e, abs_mul]
    have : |x i + z i| ≤ 3 * ‖x‖ := (abs_add_le _ _).trans (by linarith)
    calc |x i - z i| * |x i + z i| ≤ ‖x - z‖ * (3 * ‖x‖) :=
          mul_le_mul hi this (abs_nonneg _) ht
      _ = 3 * ‖x‖ * ‖x - z‖ := by ring
  unfold quarticHessian
  split_ifs with hkl hk
  · exact hp
  · rw [show -(x 0 * x 1) - -(z 0 * z 1) = -(x 0 * x 1 - z 0 * z 1) by ring, abs_neg]; exact hp
  · have e : (x 0 ^ 2 - x 1 ^ 2) / 2 - (z 0 ^ 2 - z 1 ^ 2) / 2 =
        ((x 0 ^ 2 - z 0 ^ 2) - (x 1 ^ 2 - z 1 ^ 2)) / 2 := by ring
    rw [e, abs_div, abs_two]
    have := (abs_sub _ _).trans (add_le_add (hsq 0) (hsq 1))
    linarith

/-- **The Hessian increments of the potential of an `X₁` source near the origin**: there is `C`
such that for every `X₁` source `Ω` with `‖Ω‖_{X₁} ≤ M`, at points `x`, `z` of the open upper
half-plane with `|x| ≤ 1` and `32 |x - z| ≤ |x|`,
`|D²Ψ(x) - D²Ψ(z)| ≤ C M |x|^{3/2} |x - z|^{1/2}`, `Ψ = quadrantPotential Ω`: the
quartic-subtracted increment is `O(M |x|² |x - z|^{1/2})` (Part I, Lemma 6.12,
`IncompressibleFlow.exists_abs_hessian_sub_quartic_sub_le`) and the quartic polynomial, with
coefficient at most `77 M`, contributes `O(M |x| |x - z|)`. -/
theorem exists_abs_hessian_quadrantPotential_sub_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ ≤ 1 →
      32 * ‖x - z‖ ≤ ‖x‖ → ∀ k l : Fin 2,
        |(∂[l] (∂[k] (quadrantPotential Ω))) x - (∂[l] (∂[k] (quadrantPotential Ω))) z| ≤
          C * M * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨Cx, hCx, hX⟩ := exists_weighted_hypotheses
  obtain ⟨C₅, hC₅, hW₅⟩ := IncompressibleFlow.exists_abs_hessian_sub_quartic_sub_le
    (α := 1 / 2) (a := 29 / 10) (b := 1 / 16) (γ := 2) (ε := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C₅ * Cx + 231, by positivity, fun Ω M h x z hx hz hx1 hxz k l ↦ ?_⟩
  have hM := h.nonneg
  have h5 := hW₅ h.isHolderVorticity (hX h).1 (hX h).2 x z hx hz hx1 hxz k l
  have hd : |quarticCoefficient Ω| ≤ 77 * M :=
    (abs_coefficients_le hM h.continuousOn h.odd
      ((weightedNorm_growWeight_le_sourceNorm Ω).trans h.norm_le)).2
  set r := ‖x‖ with hr
  set t := ‖x - z‖ with ht
  have hr0 : 0 ≤ r := norm_nonneg _
  have ht0 : 0 ≤ t := norm_nonneg _
  have htr : t ≤ r := by linarith
  have hzr : ‖z‖ ≤ 2 * r := by
    have := norm_le_norm_add_norm_sub' z x
    rw [norm_sub_rev] at this
    linarith
  have hG := abs_quarticHessian_sub_le k l hzr
  have hr2 : r ^ (2 : ℝ) ≤ r ^ (3 / 2 : ℝ) := by
    rcases hr0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge h0 hx1 (by norm_num)
  have hrt := mul_le_rpow_mul_rpow_of_le hr0 ht0 htr
  have hq0 : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht0 _
  set Ψ := quadrantPotential Ω
  have e : (∂[l] (∂[k] Ψ)) x - (∂[l] (∂[k] Ψ)) z =
      (((∂[l] (∂[k] Ψ)) x - quarticCoefficient Ω * quarticHessian k l x) -
        ((∂[l] (∂[k] Ψ)) z - quarticCoefficient Ω * quarticHessian k l z)) +
      quarticCoefficient Ω * (quarticHessian k l x - quarticHessian k l z) := by ring
  rw [e]
  have b1 : C₅ * (Cx * M) * r ^ (2 : ℝ) * t ^ (1 / 2 : ℝ) ≤
      C₅ * Cx * M * (r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hr2 hq0
    calc C₅ * (Cx * M) * r ^ (2 : ℝ) * t ^ (1 / 2 : ℝ) =
          C₅ * Cx * M * (r ^ (2 : ℝ) * t ^ (1 / 2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have b2 : |quarticCoefficient Ω * (quarticHessian k l x - quarticHessian k l z)| ≤
      231 * M * (r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) := by
    rw [abs_mul]
    calc |quarticCoefficient Ω| * |quarticHessian k l x - quarticHessian k l z| ≤
          (77 * M) * (3 * r * t) := mul_le_mul hd hG (abs_nonneg _) (by positivity)
      _ = 231 * M * (r * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrt (by positivity)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ C₅ * Cx * M * (r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) +
        231 * M * (r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) := add_le_add (h5.trans b1) b2
    _ = (C₅ * Cx + 231) * M * r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by ring

/-! ### The inverse integrating factor near the origin -/

/-- **The inverse integrating factor `w = r^{-1/2}` at a point of the half disc**: for `c ≤ 1/8`
and `|y| < 1`, `0 < r`, `0 ≤ w ≤ 2`, `|w - 1| ≤ c |y|`, `|w - 1 - (c/2) y₁| ≤ 4 c² |y|²` and
`|w³ - 1| ≤ 8 c |y|`. -/
theorem inverseFactor_near {c : ℝ} (hc : 0 < c) (hc8 : c ≤ 1 / 8) {y : ℝ^2} (hy : ‖y‖ < 1) :
    0 < radius c y ∧ 0 ≤ inverseFactor c y ∧ inverseFactor c y ≤ 2 ∧
      |inverseFactor c y - 1| ≤ c * ‖y‖ ∧
      |inverseFactor c y - 1 - c / 2 * y 1| ≤ 4 * c ^ 2 * ‖y‖ ^ 2 ∧
      |inverseFactor c y ^ 3 - 1| ≤ 8 * c * ‖y‖ := by
  have hn := norm_nonneg y
  have hy1 : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
  have hcn : c * ‖y‖ ≤ 1 / 8 := by nlinarith
  have hcy : |c * y 1| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hc]
    have : c * |y 1| ≤ c * ‖y‖ := mul_le_mul_of_nonneg_left hy1 hc.le
    linarith
  have hr : 1 / 4 ≤ radius c y := by
    have := (abs_le.1 hcy).2
    simp only [radius]; linarith
  obtain ⟨he, hw3⟩ := abs_inverseFactor_sub_le hcy
  have hr0 : 0 < radius c y := by linarith
  have hsq : (c * y 1) ^ 2 ≤ c ^ 2 * ‖y‖ ^ 2 := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    rw [← sq_abs (y 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hy1 2
  have he' : |inverseFactor c y - 1 - c / 2 * y 1| ≤ 4 * c ^ 2 * ‖y‖ ^ 2 := by linarith
  have hw3' : |inverseFactor c y ^ 3 - 1| ≤ 8 * c * ‖y‖ := by
    rw [abs_mul, abs_of_pos hc] at hw3
    have : c * |y 1| ≤ c * ‖y‖ := mul_le_mul_of_nonneg_left hy1 hc.le
    linarith
  have hw1 : |inverseFactor c y - 1| ≤ c * ‖y‖ := by
    have h1 : |c / 2 * y 1| ≤ c / 2 * ‖y‖ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < c / 2)]
      exact mul_le_mul_of_nonneg_left hy1 (by positivity)
    have h2 : |inverseFactor c y - 1| ≤
        |inverseFactor c y - 1 - c / 2 * y 1| + |c / 2 * y 1| := by
      have := abs_add_le (inverseFactor c y - 1 - c / 2 * y 1) (c / 2 * y 1)
      rwa [sub_add_cancel] at this
    have hq : (c * ‖y‖) * (c * ‖y‖) ≤ 1 / 8 * (c * ‖y‖) :=
      mul_le_mul_of_nonneg_right hcn (mul_nonneg hc.le hn)
    have : 4 * c ^ 2 * ‖y‖ ^ 2 = 4 * ((c * ‖y‖) * (c * ‖y‖)) := by ring
    linarith
  exact ⟨hr0, (inverseFactor_pos hr0).le, inverseFactor_le_two hr, hw1, he', hw3'⟩

/-- **The increments of `w = r^{-1/2}`**: for points `x`, `z` of the open upper half
disc of radius `ρ ≤ 1` and `c ≤ 1/8`, `|w(x) - w(z)| ≤ 4 c |x - z|` and the increment of
`w - 1 - (c/2) y₁` is at most `4 c² ρ |x - z|`. -/
theorem inverseFactor_sub_near {c ρ : ℝ} (hc : 0 < c) (hc8 : c ≤ 1 / 8) (hρ : ρ ≤ 1)
    {x z : ℝ^2} (hx1 : 0 < x 1) (hxρ : ‖x‖ < ρ) (hz1 : 0 < z 1) (hzρ : ‖z‖ < ρ) :
    |inverseFactor c x - inverseFactor c z| ≤ 4 * c * ‖x - z‖ ∧
      |(inverseFactor c x - 1 - c / 2 * x 1) - (inverseFactor c z - 1 - c / 2 * z 1)| ≤
        4 * c ^ 2 * ρ * ‖x - z‖ := by
  have hfacts := fun (y : ℝ^2) (_ : 0 < y 1) (hy : ‖y‖ < ρ) ↦
    inverseFactor_near hc hc8 (hy.trans_le hρ)
  have hd : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < ρ → DifferentiableAt ℝ (inverseFactor c) y :=
    fun y hy1 hy ↦ (contDiffAt_inverseFactor (hfacts y hy1 hy).1).differentiableAt (by norm_num)
  have hdl : ∀ y : ℝ^2, DifferentiableAt ℝ (fun y : ℝ^2 ↦ c / 2 * y 1) y := fun y ↦
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 1).differentiableAt.const_mul _
  refine ⟨PDE.Analysis.abs_sub_le_mul_norm_sub_of_partialDeriv_le hd (fun y hy1 hy ↦ ?_)
    hx1 hxρ hz1 hzρ, ?_⟩
  · obtain ⟨hr, hw0, hw2, -⟩ := hfacts y hy1 hy
    rw [partialDeriv_inverseFactor hr 0, partialDeriv_inverseFactor hr 1]
    simp only [zero_ne_one, ite_false, ite_true, abs_zero, zero_add]
    rw [abs_of_nonneg (by positivity)]
    have : inverseFactor c y ^ 3 ≤ 8 := by
      calc inverseFactor c y ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hw0 hw2 3
        _ = 8 := by norm_num
    nlinarith
  · have hg := PDE.Analysis.abs_sub_le_mul_norm_sub_of_partialDeriv_le
      (g := fun y ↦ inverseFactor c y - 1 - c / 2 * y 1) (r := ρ) (K := 4 * c ^ 2 * ρ)
      (fun y hy1 hy ↦ ((hd y hy1 hy).sub_const 1).sub (hdl y)) (fun y hy1 hy ↦ ?_)
      hx1 hxρ hz1 hzρ
    · exact hg
    obtain ⟨hr, -, -, -, -, hw3⟩ := hfacts y hy1 hy
    have hpk : ∀ k : Fin 2, (∂[k] fun y ↦ inverseFactor c y - 1 - c / 2 * y 1) y =
        (if k = 1 then c / 2 * inverseFactor c y ^ 3 else 0) -
          (if k = 1 then c / 2 else 0) := fun k ↦ by
      rw [partialDeriv_sub (f := fun y ↦ inverseFactor c y - 1) (g := fun y ↦ c / 2 * y 1)
          ((hd y hy1 hy).sub_const 1) (hdl y),
        partialDeriv_sub (f := inverseFactor c) (g := fun _ ↦ (1 : ℝ)) (hd y hy1 hy)
          (differentiableAt_const _), partialDeriv_const, sub_zero,
        partialDeriv_inverseFactor hr k, partialDeriv_const_mul_apply (c / 2) (fun y : ℝ^2 ↦ y 1),
        partialDeriv_coord]
      fin_cases k <;> simp
    rw [hpk 0, hpk 1]
    simp only [zero_ne_one, ite_false, ite_true, sub_zero, abs_zero, zero_add]
    rw [show c / 2 * inverseFactor c y ^ 3 - c / 2 = c / 2 * (inverseFactor c y ^ 3 - 1) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < c / 2)]
    have : ‖y‖ ≤ ρ := hy.le
    calc c / 2 * |inverseFactor c y ^ 3 - 1| ≤ c / 2 * (8 * c * ‖y‖) :=
          mul_le_mul_of_nonneg_left hw3 (by positivity)
      _ ≤ c / 2 * (8 * c * ρ) := by gcongr
      _ = 4 * c ^ 2 * ρ := by ring

/-! ### The increments of the velocity remainder -/

/-- The increments of the Hessian of the correction profile: `|D²κ(x) - D²κ(z)| ≤ 3 |x| |x - z|`
for `|x|, |z| < 1` and `|z| ≤ 2 |x|`. -/
theorem abs_hessian_correctionProfile_sub_le {x z : ℝ^2} (hx : ‖x‖ < 1) (hz : ‖z‖ < 1)
    (hzx : ‖z‖ ≤ 2 * ‖x‖) (k l : Fin 2) :
    |(∂[l] (∂[k] correctionProfile)) x - (∂[l] (∂[k] correctionProfile)) z| ≤
      3 * ‖x‖ * ‖x - z‖ := by
  rw [hessian_correctionProfile_eq hx, hessian_correctionProfile_eq hz]
  have hG := abs_quarticHessian_sub_le 0 0 hzx
  have hG' := abs_quarticHessian_sub_le 0 1 hzx
  have h0 : 0 ≤ 3 * ‖x‖ * ‖x - z‖ := by positivity
  simp only [quarticHessian, ite_true, Fin.isValue, zero_ne_one, ite_false] at hG hG'
  split_ifs with hkl hk
  · simpa using h0
  · rw [show -(x 0 * x 1) - -(z 0 * z 1) = -(x 0 * x 1 - z 0 * z 1) by ring, abs_neg]
    exact hG
  · -- `-(x₁² - z₁²)/2`, bounded through the quartic Hessian bound of `x₀x₁`-type products
    have hi : |x 1 - z 1| ≤ ‖x - z‖ := by simpa using PiLp.norm_apply_le (x - z) 1
    have hx1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
    have hz1 : |z 1| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 1
    have e : -(1 / 2) * x 1 ^ 2 - -(1 / 2) * z 1 ^ 2 = -(1 / 2) * ((x 1 - z 1) * (x 1 + z 1)) := by
      ring
    rw [e, abs_mul, abs_mul]
    have : |x 1 + z 1| ≤ 3 * ‖x‖ := (abs_add_le _ _).trans (by linarith)
    have hb : |x 1 - z 1| * |x 1 + z 1| ≤ ‖x - z‖ * (3 * ‖x‖) :=
      mul_le_mul hi this (abs_nonneg _) (norm_nonneg _)
    rw [show |(-(1 / 2) : ℝ)| = 1 / 2 by norm_num]
    nlinarith [norm_nonneg x, norm_nonneg (x - z)]

/-- The triangle inequality for five terms. -/
theorem abs_add_add_add_add_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b,
    neg_abs_le c, le_abs_self c, neg_abs_le d, le_abs_self d, neg_abs_le e, le_abs_self e]

/-- The increment of a product from the increments and bounds of the factors. -/
theorem abs_mul_sub_mul_le_of_le {p q p' q' Dp Q P' Dq : ℝ} (hp : |p - p'| ≤ Dp)
    (hq : |q| ≤ Q) (hp' : |p'| ≤ P') (hq' : |q - q'| ≤ Dq) (hDp : 0 ≤ Dp) (hP' : 0 ≤ P') :
    |p * q - p' * q'| ≤ Dp * Q + P' * Dq :=
  (abs_mul_sub_mul_le' p q p' q').trans
    (add_le_add (mul_le_mul hp hq (abs_nonneg _) hDp) (mul_le_mul hp' hq' (abs_nonneg _) hP'))

/-- `|a⁵ - b⁵| ≤ 80 |a - b|` for `a, b ∈ [0, 2]`, and `|a³ - b³| ≤ 12 |a - b|`. -/
theorem abs_pow_sub_pow_le_of_le_two {a b : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 2) (hb : 0 ≤ b)
    (hb2 : b ≤ 2) : |a ^ 3 - b ^ 3| ≤ 12 * |a - b| ∧ |a ^ 5 - b ^ 5| ≤ 80 * |a - b| := by
  constructor
  · rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ a ^ 2 + a * b + b ^ 2)]
    have : a ^ 2 + a * b + b ^ 2 ≤ 12 := by nlinarith
    nlinarith [abs_nonneg (a - b)]
  · rw [show a ^ 5 - b ^ 5 = (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) by
      ring, abs_mul, abs_of_nonneg (by positivity :
        0 ≤ a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4)]
    have h4 : a ^ 4 ≤ 16 := by
      have := pow_le_pow_left₀ ha ha2 4; norm_num at this; linarith
    have h4' : b ^ 4 ≤ 16 := by
      have := pow_le_pow_left₀ hb hb2 4; norm_num at this; linarith
    have hab : a * b ≤ 4 := by nlinarith
    have : a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 ≤ 80 := by
      have h1 : a ^ 3 * b ≤ 16 := by
        have : a ^ 2 ≤ 4 := by nlinarith
        nlinarith
      have h2 : a * b ^ 3 ≤ 16 := by
        have : b ^ 2 ≤ 4 := by nlinarith
        nlinarith
      have h3 : a ^ 2 * b ^ 2 ≤ 16 := by
        have hab0 := mul_nonneg ha hb
        have e : a ^ 2 * b ^ 2 = (a * b) ^ 2 := by ring
        rw [e]; nlinarith
      linarith
    nlinarith [abs_nonneg (a - b)]

/-- The algebra of the increments of the entries `∂₀(u - u_2D)₀` and `∂₁(u - u_2D)₁ - C_l m y₁`:
`σ (H + (A - m)(w - 1) + m e) + (c/2) G w³ + (c/2) m y₁ (w³ - 1)` at `x` and `z`, `|σ| = 1`. -/
theorem abs_increment_strain_le {σ Hx Hz Ax Az Gx Gz wx wz ex ez x1 z1 m c KH KN KN' E W
    M₃ sq r t N N' : ℝ} (hσ : |σ| = 1)
    (hH : |Hx - Hz| ≤ KH * E * W) (hA : |Ax - Az| ≤ M₃ * sq + KH * E * W)
    (hAz : |Az - m| ≤ N * (2 * r)) (hwx1 : |wx - 1| ≤ c * r) (hw : |wx - wz| ≤ 4 * c * t)
    (he : |ex - ez| ≤ 8 * c ^ 2 * r * t) (hG : |Gx - Gz| ≤ 4 * N * r * t)
    (hGz : |Gz| ≤ N' * (2 * r) ^ 2) (hwx0 : 0 ≤ wx) (hwx2 : wx ≤ 2) (hwz0 : 0 ≤ wz)
    (hwz2 : wz ≤ 2) (hw3x : |wx ^ 3 - 1| ≤ 8 * c * r) (hx1z1 : |x1 - z1| ≤ t)
    (hz1 : |z1| ≤ 2 * r) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 ≤ t)
    (hrsq : r * sq = W) (hrt : r * t ≤ W) (hr2t : r ^ 2 * t ≤ W) (hsq : 0 ≤ sq)
    (hKH : 0 ≤ KH) (hE : 0 ≤ E) (hN : 0 ≤ N) (hN' : 0 ≤ N') (hM₃ : 0 ≤ M₃)
    (hcM₃ : c * M₃ ≤ E) (hcN : c * N ≤ KN * E) (hcN' : c * N' ≤ KN' * E)
    (hcm : c ^ 2 * |m| ≤ 67 * E) :
    |(σ * (Hx + (Ax - m) * (wx - 1) + m * ex) + c / 2 * (Gx * wx ^ 3) +
        c / 2 * m * (x1 * (wx ^ 3 - 1))) -
      (σ * (Hz + (Az - m) * (wz - 1) + m * ez) + c / 2 * (Gz * wz ^ 3) +
        c / 2 * m * (z1 * (wz ^ 3 - 1)))| ≤
      (2 * KH + 1 + 24 * KN + 96 * KN' + 4020) * E * W := by
  have hW : 0 ≤ W := hrt.trans' (mul_nonneg hr ht)
  obtain ⟨h3, -⟩ := abs_pow_sub_pow_le_of_le_two hwx0 hwx2 hwz0 hwz2
  have e : (σ * (Hx + (Ax - m) * (wx - 1) + m * ex) + c / 2 * (Gx * wx ^ 3) +
        c / 2 * m * (x1 * (wx ^ 3 - 1))) -
      (σ * (Hz + (Az - m) * (wz - 1) + m * ez) + c / 2 * (Gz * wz ^ 3) +
        c / 2 * m * (z1 * (wz ^ 3 - 1))) =
      σ * (Hx - Hz) + σ * ((Ax - m) * (wx - 1) - (Az - m) * (wz - 1)) + σ * (m * (ex - ez)) +
        c / 2 * (Gx * wx ^ 3 - Gz * wz ^ 3) +
        c / 2 * m * (x1 * (wx ^ 3 - 1) - z1 * (wz ^ 3 - 1)) := by ring
  rw [e]
  refine (abs_add_add_add_add_le _ _ _ _ _).trans ?_
  simp only [abs_mul σ, hσ, one_mul]
  -- the five terms
  have t2 : |(Ax - m) * (wx - 1) - (Az - m) * (wz - 1)| ≤ (1 + KH + 8 * KN) * E * W := by
    have hA' : |Ax - m - (Az - m)| ≤ M₃ * sq + KH * E * W := by
      rw [show Ax - m - (Az - m) = Ax - Az by ring]; exact hA
    have hw' : |wx - 1 - (wz - 1)| ≤ 4 * c * t := by
      rw [show wx - 1 - (wz - 1) = wx - wz by ring]; exact hw
    have h := abs_mul_sub_mul_le_of_le hA' hwx1 hAz hw' (by positivity) (by positivity)
    refine h.trans ?_
    have a1 : (M₃ * sq + KH * E * W) * (c * r) = (c * M₃) * (r * sq) + (c * r) * (KH * E * W) := by
      ring
    have a2 : (c * M₃) * (r * sq) ≤ E * W := by
      rw [hrsq]; exact mul_le_mul_of_nonneg_right hcM₃ hW
    have a3 : (c * r) * (KH * E * W) ≤ KH * E * W := by
      have : c * r ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (by positivity) this
    have a4 : N * (2 * r) * (4 * c * t) = 8 * ((c * N) * (r * t)) := by ring
    have a5 : (c * N) * (r * t) ≤ (KN * E) * W := mul_le_mul hcN hrt (by positivity)
      (le_trans (by positivity) hcN)
    have e6 : (1 + KH + 8 * KN) * E * W = E * W + KH * E * W + 8 * ((KN * E) * W) := by ring
    rw [a1, a4, e6]; linarith
  have t3 : |m * (ex - ez)| ≤ 536 * E * W := by
    rw [abs_mul]
    have h1 : |m| * |ex - ez| ≤ |m| * (8 * c ^ 2 * r * t) :=
      mul_le_mul_of_nonneg_left he (abs_nonneg _)
    have h2 : |m| * (8 * c ^ 2 * r * t) = 8 * ((c ^ 2 * |m|) * (r * t)) := by ring
    have h3 : (c ^ 2 * |m|) * (r * t) ≤ (67 * E) * W := mul_le_mul hcm hrt (by positivity)
      (by positivity)
    have h4 : 536 * E * W = 8 * ((67 * E) * W) := by ring
    linarith
  have t4 : |c / 2 * (Gx * wx ^ 3 - Gz * wz ^ 3)| ≤ (16 * KN + 96 * KN') * E * W := by
    have hwx3 : |wx ^ 3| ≤ 8 := by
      rw [abs_of_nonneg (by positivity)]
      calc wx ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hwx0 hwx2 3
        _ = 8 := by norm_num
    have h := abs_mul_sub_mul_le_of_le (p := Gx) (q := wx ^ 3) (p' := Gz) (q' := wz ^ 3) hG
      hwx3 hGz (h3.trans (mul_le_mul_of_nonneg_left hw (by norm_num))) (by positivity)
      (by positivity)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2)]
    have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c / 2)
    refine h1.trans ?_
    have e1 : c / 2 * (4 * N * r * t * 8 + N' * (2 * r) ^ 2 * (12 * (4 * c * t))) =
        16 * ((c * N) * (r * t)) + 96 * (c * ((c * N') * (r ^ 2 * t))) := by ring
    have a1 : (c * N) * (r * t) ≤ (KN * E) * W := mul_le_mul hcN hrt (by positivity)
      (le_trans (by positivity) hcN)
    have a2 : (c * N') * (r ^ 2 * t) ≤ (KN' * E) * W := mul_le_mul hcN' hr2t (by positivity)
      (le_trans (by positivity) hcN')
    have a3 : c * ((c * N') * (r ^ 2 * t)) ≤ (c * N') * (r ^ 2 * t) :=
      mul_le_of_le_one_left (by positivity) hc1
    have e2 : (16 * KN + 96 * KN') * E * W = 16 * ((KN * E) * W) + 96 * ((KN' * E) * W) := by
      ring
    rw [e1, e2]; linarith
  have t5 : |c / 2 * m * (x1 * (wx ^ 3 - 1) - z1 * (wz ^ 3 - 1))| ≤ 3484 * E * W := by
    have hw3 : |wx ^ 3 - 1 - (wz ^ 3 - 1)| ≤ 12 * (4 * c * t) := by
      rw [show wx ^ 3 - 1 - (wz ^ 3 - 1) = wx ^ 3 - wz ^ 3 by ring]
      exact h3.trans (mul_le_mul_of_nonneg_left hw (by norm_num))
    have hi : |x1 * (wx ^ 3 - 1) - z1 * (wz ^ 3 - 1)| ≤
        t * (8 * c * r) + 2 * r * (12 * (4 * c * t)) :=
      abs_mul_sub_mul_le_of_le hx1z1 hw3x hz1 hw3 ht (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2)]
    have h1 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ c / 2 * |m|)
    refine h1.trans ?_
    have e1 : c / 2 * |m| * (t * (8 * c * r) + 2 * r * (12 * (4 * c * t))) =
        52 * ((c ^ 2 * |m|) * (r * t)) := by ring
    have a1 : (c ^ 2 * |m|) * (r * t) ≤ (67 * E) * W := mul_le_mul hcm hrt (by positivity)
      (by positivity)
    have e2 : 3484 * E * W = 52 * ((67 * E) * W) := by ring
    rw [e1]; linarith
  have e3 : (2 * KH + 1 + 24 * KN + 96 * KN' + 4020) * E * W =
      KH * E * W + (1 + KH + 8 * KN) * E * W + 536 * E * W + (16 * KN + 96 * KN') * E * W +
        3484 * E * W := by ring
  rw [e3]; linarith

/-- The algebra of the increments of `σ (H + A (w - 1))` with `|A(z)| ≤ 2 N |x|`. -/
theorem abs_increment_diag_le {σ Hx Hz Ax Az wx wz c KH KN E W M₃ sq r t N : ℝ}
    (hσ : |σ| = 1) (hH : |Hx - Hz| ≤ KH * E * W) (hA : |Ax - Az| ≤ M₃ * sq + KH * E * W)
    (hAz : |Az| ≤ N * (2 * r)) (hwx1 : |wx - 1| ≤ c * r) (hw : |wx - wz| ≤ 4 * c * t)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 ≤ t)
    (hrsq : r * sq = W) (hrt : r * t ≤ W) (hsq : 0 ≤ sq) (hKH : 0 ≤ KH) (hE : 0 ≤ E)
    (hN : 0 ≤ N) (hM₃ : 0 ≤ M₃) (hcM₃ : c * M₃ ≤ E) (hcN : c * N ≤ KN * E) :
    |σ * (Hx + Ax * (wx - 1)) - σ * (Hz + Az * (wz - 1))| ≤ (2 * KH + 1 + 8 * KN) * E * W := by
  have hW : 0 ≤ W := hrt.trans' (mul_nonneg hr ht)
  rw [← mul_sub, abs_mul, hσ, one_mul,
    show Hx + Ax * (wx - 1) - (Hz + Az * (wz - 1)) =
      (Hx - Hz) + (Ax * (wx - 1) - Az * (wz - 1)) by ring]
  refine (abs_add_le _ _).trans ?_
  have hw' : |wx - 1 - (wz - 1)| ≤ 4 * c * t := by
    rw [show wx - 1 - (wz - 1) = wx - wz by ring]; exact hw
  have h := abs_mul_sub_mul_le_of_le hA hwx1 hAz hw' (by positivity) (by positivity)
  have a1 : (M₃ * sq + KH * E * W) * (c * r) = (c * M₃) * (r * sq) + (c * r) * (KH * E * W) := by
    ring
  have a2 : (c * M₃) * (r * sq) ≤ E * W := by
    rw [hrsq]; exact mul_le_mul_of_nonneg_right hcM₃ hW
  have a3 : (c * r) * (KH * E * W) ≤ KH * E * W := by
    have : c * r ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (by positivity) this
  have a4 : N * (2 * r) * (4 * c * t) = 8 * ((c * N) * (r * t)) := by ring
  have a5 : (c * N) * (r * t) ≤ (KN * E) * W := mul_le_mul hcN hrt (by positivity)
    (le_trans (by positivity) hcN)
  have e6 : (2 * KH + 1 + 8 * KN) * E * W = KH * E * W + (E * W + KH * E * W +
      8 * ((KN * E) * W)) := by ring
  rw [a1, a4] at h
  rw [e6]; linarith

/-- The algebra of the increments of the quartic term `(3 c²/4) P w⁵` with
`P = m x₀ x₁ + π`. -/
theorem abs_increment_quartic_le {Vx Vz wx wz m x0 x1 z0 z1 πx πz c E W r t N' KN' : ℝ}
    (hVx : Vx = m * (x0 * x1) + πx) (hVz : Vz = m * (z0 * z1) + πz)
    (hπ : |πx - πz| ≤ 8 * N' * r ^ 2 * t) (hπz : |πz| ≤ 2 * N' * (2 * r) ^ 3)
    (hxz : |x0 * x1 - z0 * z1| ≤ 3 * r * t) (hz : |z0 * z1| ≤ (2 * r) ^ 2)
    (hwx0 : 0 ≤ wx) (hwx2 : wx ≤ 2) (hwz0 : 0 ≤ wz) (hwz2 : wz ≤ 2)
    (hw : |wx - wz| ≤ 4 * c * t) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ht : 0 ≤ t) (hrt : r * t ≤ W) (hr2t : r ^ 2 * t ≤ W) (hE : 0 ≤ E) (hN' : 0 ≤ N')
    (hcN' : c * N' ≤ KN' * E) (hcm : c ^ 2 * |m| ≤ 67 * E) :
    |3 * c ^ 2 / 4 * (Vx * wx ^ 5) - 3 * c ^ 2 / 4 * (Vz * wz ^ 5)| ≤
      (69144 + 4032 * KN') * E * W := by
  have hW : 0 ≤ W := hrt.trans' (mul_nonneg hr ht)
  obtain ⟨-, h5⟩ := abs_pow_sub_pow_le_of_le_two hwx0 hwx2 hwz0 hwz2
  have hwx5 : |wx ^ 5| ≤ 32 := by
    rw [abs_of_nonneg (by positivity)]
    calc wx ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ hwx0 hwx2 5
      _ = 32 := by norm_num
  have hV : |Vx - Vz| ≤ |m| * (3 * r * t) + 8 * N' * r ^ 2 * t := by
    rw [hVx, hVz, show m * (x0 * x1) + πx - (m * (z0 * z1) + πz) =
      m * (x0 * x1 - z0 * z1) + (πx - πz) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hπ)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxz (abs_nonneg _)
  have hVz' : |Vz| ≤ |m| * (2 * r) ^ 2 + 2 * N' * (2 * r) ^ 3 := by
    rw [hVz]
    refine (abs_add_le _ _).trans (add_le_add ?_ hπz)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have h := abs_mul_sub_mul_le_of_le hV hwx5 hVz' (h5.trans (mul_le_mul_of_nonneg_left hw
    (by norm_num))) (by positivity) (by positivity)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * c ^ 2 / 4)]
  have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3 * c ^ 2 / 4)
  refine h1.trans ?_
  have e1 : 3 * c ^ 2 / 4 * ((|m| * (3 * r * t) + 8 * N' * r ^ 2 * t) * 32 +
      (|m| * (2 * r) ^ 2 + 2 * N' * (2 * r) ^ 3) * (80 * (4 * c * t))) =
      72 * ((c ^ 2 * |m|) * (r * t)) + 192 * (c * ((c * N') * (r ^ 2 * t))) +
        960 * (c * ((c ^ 2 * |m|) * (r * (r * t)))) +
        3840 * (c ^ 2 * ((c * N') * (r * (r ^ 2 * t)))) := by ring
  rw [e1]
  have a1 : (c ^ 2 * |m|) * (r * t) ≤ (67 * E) * W := mul_le_mul hcm hrt (by positivity)
    (by positivity)
  have a2 : (c * N') * (r ^ 2 * t) ≤ (KN' * E) * W := mul_le_mul hcN' hr2t (by positivity)
    (le_trans (by positivity) hcN')
  have a3 : c * ((c * N') * (r ^ 2 * t)) ≤ (KN' * E) * W :=
    (mul_le_of_le_one_left (by positivity) hc1).trans a2
  have a4 : c * ((c ^ 2 * |m|) * (r * (r * t))) ≤ (67 * E) * W := by
    have : (c ^ 2 * |m|) * (r * (r * t)) ≤ (c ^ 2 * |m|) * (r * t) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hr1) (by positivity)
    exact (mul_le_of_le_one_left (by positivity) hc1).trans (this.trans a1)
  have a5 : c ^ 2 * ((c * N') * (r * (r ^ 2 * t))) ≤ (KN' * E) * W := by
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have : (c * N') * (r * (r ^ 2 * t)) ≤ (c * N') * (r ^ 2 * t) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hr1) (by positivity)
    exact (mul_le_of_le_one_left (by positivity) hc2).trans (this.trans a2)
  have e2 : (69144 + 4032 * KN') * E * W = 72 * ((67 * E) * W) + 192 * ((KN' * E) * W) +
      960 * ((67 * E) * W) + 3840 * ((KN' * E) * W) := by ring
  rw [e2]; linarith

end Euler.BoundaryBlowup
