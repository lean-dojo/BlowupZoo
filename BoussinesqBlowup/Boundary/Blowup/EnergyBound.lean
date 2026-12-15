/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Energy
public import PDE.Spaces.Holder.ScaleInvariant
import BoussinesqBlowup.Boundary.Analysis.AnisotropicWeight
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
import BoussinesqBlowup.Boundary.Analysis.HolderGap
import PDE.Analysis.Calculus.Radial.PowerSum
import PDE.Analysis.Calculus.Radial.RealPower
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The initial energy from weighted jet bounds

## Motivation

Which pointwise smallness of a perturbation and of its gradient makes the energy `E₄` small?
The construction of smooth data near the profile needs such a criterion (step 6 of the outline,
blowup; question `bb-steps`).

## The idea

Every term of the energy `E₄` of Part I (5.81) is a weighted sup norm, a weighted Hölder
seminorm, a strain functional or a Taylor coefficient at the origin of one of the components
`ω, η, ξ`. All the weights are sums of powers `|x|^p`, possibly times `|x₁|^{-1/2}`, with
exponents in a bounded range. So a single pointwise bound

```text
(|x|^{-3} + |x|^b) (|f(x)| + |x| |Df(x)|) ≤ δ      on the upper half-plane,
```

with `b = 1/4` for `ω` and `b = 1/2` for `η, ξ`, together with the vanishing of the components on
the vertical axis and of the two Taylor coefficients `ω_xy(0)`, `η_xy(0)`, bounds `E₄` by a fixed
multiple of `δ`:

* the singular factor `|x₁|^{-1/2}` is absorbed by the vanishing on the axis: on the horizontal
  segment from the axis to `x` the mean value theorem gives a factor `x₁`;
* the Hölder seminorms with the anisotropic gap weights follow from the scale-invariant bound
  `HolderSpace.weightedSeminorm_le_of_rpow_bounds`;
* the strain functionals are dominated by `∫ |y|^{-2} / (|y|^{-3} + |y|^b)`, which is finite for
  `b > 0`.

This is the step from smooth approximation to small initial energy in the construction of
admissible data (Part I, Theorems 3 and 4).

## Main results

* `jetWeight`, `IsSmallJet`, `jetExponent`, `IsSmallState`: the weight `|x|^{-3} + |x|^b`, the
  jet bound for one function, the exponents of the three components, and the jet bounds for a
  perturbation state with `ω_xy(0) = η_xy(0) = 0` (definitions).
* `IsSmallJet.abs_mul_sqrt_le`: the axis factor,
  `|f(x)| (|x|^{-3} + |x|^b) √|x| ≤ 4 δ √x₁` on the quadrant (all small jets with `0 ≤ b ≤ 1`).
* `IsSmallJet.abs_mul_decayWeight_le`, `IsSmallJet.abs_mul_growWeight_le`,
  `IsSmallJet.abs_mul_axisWeight_le`: the three kinds of sup weights against a small jet.
* `IsSmallJet.weightedHolder_le`: the weighted Hölder seminorm of a small jet.
* `integrable_rpow_div_jetWeight`, `abs_strainAtOrigin_le`: the strain majorant is integrable,
  and `|c_ω(g)| ≤ (2/π) (∫ |y|^{-2} / (|y|^{-3} + |y|^b)) δ` (all `b > 0`).
* `decayConstant`, `growConstant`, `holderConstant`, `axisConstant`, `strainConstant`,
  `energyConstant`: the constants of the bounds (definitions).
* `energy₄_le_of_isSmallState`: `E₄(W, W) ≤ energyConstant · δ` (all states with
  `IsSmallState δ W`).

## Relations

The energy and its parts are defined in `Interfaces/Energy.lean`, the weights in
`Interfaces/Weights.lean`. The module uses `holderGap_mul_rpow_le`, `convex_quadrant` and
`isOpen_quadrant` of `Analysis/EnergyContinuity.lean`, and
`HolderSpace.weightedSeminorm_le_of_rpow_bounds` and
`PDE.Analysis.Radial.hasFDerivAt_sum_mul_norm_rpow` of PDEAtlas.

`Blowup/InitialData.lean` builds functions with small jets and `Blowup/SmoothData.lean` concludes
with `energy₄_le_of_isSmallState` that smooth data with small initial energy exist.
`Stability/VelocityFunctionals.lean` uses the same theorem to bound the energy of a localized
state. For 3D Euler, `EulerBlowup/Boundary/Blowup/InitialData.lean` and
`EulerBlowup/Boundary/Stability/FunctionalBounds.lean` use `IsSmallJet` and the constants.

## What stays open

The constant `energyConstant` contains the integrals `strainConstant`, which are not computed;
only its existence as a real number is used.
-/

@[expose] public section

noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set
open scoped ENNReal

set_option linter.missingDocs true

/-- The weight `|x|^{-3} + |x|^b` of the jet bounds. -/
def jetWeight (b : ℝ) (x : ℝ^2) : ℝ :=
  ‖x‖ ^ (-3 : ℝ) + ‖x‖ ^ b

/-- `f` is differentiable on the upper half-plane, vanishes on the vertical axis, and satisfies
`(|x|^{-3} + |x|^b) (|f(x)| + |x| ‖Df(x)‖) ≤ δ` there. -/
structure IsSmallJet (b δ : ℝ) (f : ℝ^2 → ℝ) : Prop where
  /-- Differentiability on the open upper half-plane. -/
  differentiableOn : DifferentiableOn ℝ f upperHalfPlane
  /-- Vanishing on the vertical axis. -/
  axis : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → f x = 0
  /-- The weighted jet bound. -/
  bound : ∀ x ∈ upperHalfPlane, jetWeight b x * (|f x| + ‖x‖ * ‖fderiv ℝ f x‖) ≤ δ

/-- Points of the upper half-plane are nonzero. -/
theorem norm_pos_of_mem_upperHalfPlane {x : ℝ^2} (hx : x ∈ upperHalfPlane) : 0 < ‖x‖ := by
  refine norm_pos_iff.2 fun h ↦ ?_
  have : (0 : ℝ) < x 1 := hx
  simp [h] at this

/-- The jet weight is positive away from the origin. -/
theorem jetWeight_pos (b : ℝ) {x : ℝ^2} (hx : 0 < ‖x‖) : 0 < jetWeight b x :=
  add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _)

/-- The open quadrant lies in the upper half-plane. -/
theorem quadrant_subset_upperHalfPlane : quadrant ⊆ upperHalfPlane := fun _ hx ↦ hx.2

/-- A power `|x|^p` with `-3 ≤ p ≤ b` is at most the jet weight. Proof: for `|x| ≤ 1` it is at
most `|x|^{-3}`, and for `|x| ≥ 1` at most `|x|^b`. -/
theorem rpow_le_jetWeight {b p : ℝ} {x : ℝ^2} (hx : 0 < ‖x‖) (hp₀ : -3 ≤ p) (hp₁ : p ≤ b) :
    ‖x‖ ^ p ≤ jetWeight b x :=
  HolderSpace.rpow_le_rpow_neg_add_rpow hx (by linarith) hp₁

/-- A finite sum of powers with exponents in `[-3, b]` is at most the sum of the absolute values
of its coefficients times the jet weight. -/
theorem sum_mul_rpow_le_jetWeight {ι : Type*} (s : Finset ι) (c e : ι → ℝ) {b : ℝ} {x : ℝ^2}
    (hx : 0 < ‖x‖) (he : ∀ k ∈ s, -3 ≤ e k ∧ e k ≤ b) :
    |∑ k ∈ s, c k * ‖x‖ ^ e k| ≤ (∑ k ∈ s, |c k|) * jetWeight b x := by
  calc |∑ k ∈ s, c k * ‖x‖ ^ e k| ≤ ∑ k ∈ s, |c k * ‖x‖ ^ e k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ s, |c k| * jetWeight b x := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
        exact mul_le_mul_of_nonneg_left (rpow_le_jetWeight hx (he k hk).1 (he k hk).2)
          (abs_nonneg _)
    _ = (∑ k ∈ s, |c k|) * jetWeight b x := by rw [Finset.sum_mul]

/-- The value part of a small jet. -/
theorem IsSmallJet.abs_le {b δ : ℝ} {f : ℝ^2 → ℝ} (h : IsSmallJet b δ f) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) : |f x| * jetWeight b x ≤ δ := by
  have hw := jetWeight_pos b (norm_pos_of_mem_upperHalfPlane hx)
  have := h.bound x hx
  nlinarith [norm_nonneg x, norm_nonneg (fderiv ℝ f x), mul_nonneg (norm_nonneg x)
    (norm_nonneg (fderiv ℝ f x)), mul_nonneg hw.le (mul_nonneg (norm_nonneg x)
    (norm_nonneg (fderiv ℝ f x)))]

/-- The derivative part of a small jet. -/
theorem IsSmallJet.norm_fderiv_le {b δ : ℝ} {f : ℝ^2 → ℝ} (h : IsSmallJet b δ f) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) : ‖x‖ * ‖fderiv ℝ f x‖ * jetWeight b x ≤ δ := by
  have hw := jetWeight_pos b (norm_pos_of_mem_upperHalfPlane hx)
  have := h.bound x hx
  nlinarith [abs_nonneg (f x), mul_nonneg hw.le (abs_nonneg (f x))]

/-- The bound of a small jet is nonnegative. -/
theorem IsSmallJet.nonneg {b δ : ℝ} {f : ℝ^2 → ℝ} (h : IsSmallJet b δ f) : 0 ≤ δ := by
  have hx : (EuclideanSpace.single 1 1 : ℝ^2) ∈ upperHalfPlane := by
    change (0 : ℝ) < (EuclideanSpace.single 1 1 : ℝ^2) 1
    simp
  have hw := jetWeight_pos b (norm_pos_of_mem_upperHalfPlane hx)
  exact (mul_nonneg hw.le (abs_nonneg _)).trans ((mul_comm _ _).le.trans (h.abs_le hx))

/-- **The axis factor.** A small jet vanishing on the vertical axis absorbs the singular factor
`|x₁|^{-1/2}`: on the quadrant `|f(x)| (|x|^{-3} + |x|^b) √|x| ≤ 4 δ √x₁` for `0 ≤ b ≤ 1`. For
`x₁ ≥ |x|/2` this is the value bound; otherwise the horizontal segment from the axis to `x` stays
at radius between `|x|/2` and `|x|`, and the mean value theorem applies. The weights of the
energy with the factor `|x₁|^{-1/2}` are bounded through it. -/
theorem IsSmallJet.abs_mul_sqrt_le {b δ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {f : ℝ^2 → ℝ}
    (h : IsSmallJet b δ f) {x : ℝ^2} (hx : x ∈ quadrant) :
    |f x| * jetWeight b x * √‖x‖ ≤ 4 * δ * √(x 0) := by
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  have hxH : x ∈ upperHalfPlane := hx.2
  have hr : 0 < ‖x‖ := norm_pos_of_mem_upperHalfPlane hxH
  have hδ := h.nonneg
  have hw := jetWeight_pos b hr
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hx0le : x 0 ≤ ‖x‖ := by
    have := abs_le_of_sq_le_sq' (show x 0 ^ 2 ≤ ‖x‖ ^ 2 by nlinarith) hr.le
    linarith [this.2]
  rcases le_or_gt (‖x‖ / 2) (x 0) with hA | hB
  · have h1 : |f x| * jetWeight b x ≤ δ := h.abs_le hxH
    have h2 : √‖x‖ ≤ 2 * √(x 0) := by
      rw [show (2 : ℝ) * √(x 0) = √(4 * x 0) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    calc |f x| * jetWeight b x * √‖x‖ ≤ δ * (2 * √(x 0)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) hδ
      _ ≤ 4 * δ * √(x 0) := by nlinarith [Real.sqrt_nonneg (x 0)]
  · -- the point of the axis at the height of `x`
    set p : ℝ^2 := x - x 0 • EuclideanSpace.single 0 1 with hp
    have hp0 : p 0 = 0 := by simp [hp]
    have hp1 : p 1 = x 1 := by simp [hp]
    have hfp : f p = 0 := h.axis p hp0 (hp1 ▸ hx1)
    have hxp : ‖x - p‖ = x 0 := by
      rw [hp, sub_sub_cancel, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg hx0.le]
    have hx1big : ‖x‖ / 2 ≤ x 1 := by nlinarith
    -- points of the segment
    have hseg (y : ℝ^2) (hy : y ∈ segment ℝ p x) :
        y ∈ upperHalfPlane ∧ ‖x‖ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ ‖x‖ := by
      obtain ⟨a, c, ha, hc, hac, rfl⟩ := hy
      have hy1 : (a • p + c • x) 1 = x 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp1]
        rw [← add_mul, hac, one_mul]
      have hy0 : (a • p + c • x) 0 = c * x 0 := by
        simp [hp0]
      have hc1 : c ≤ 1 := by linarith
      have hsq : ‖a • p + c • x‖ ^ 2 = (c * x 0) ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hy0, hy1]
      refine ⟨by change 0 < (a • p + c • x) 1; rw [hy1]; exact hx1, ?_, ?_⟩
      · have : (‖x‖ / 2) ^ 2 ≤ ‖a • p + c • x‖ ^ 2 := by
          rw [hsq]; nlinarith [sq_nonneg (c * x 0)]
        exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 this
      · have : ‖a • p + c • x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [hsq, hnorm_sq]
          have : (c * x 0) ^ 2 ≤ x 0 ^ 2 := by
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
          linarith
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    -- the derivative bound along the segment
    set C := 4 * δ / (‖x‖ * jetWeight b x) with hC
    have hderiv (y : ℝ^2) (hy : y ∈ segment ℝ p x) : ‖fderiv ℝ f y‖ ≤ C := by
      obtain ⟨hyH, hylo, hyhi⟩ := hseg y hy
      have hry : 0 < ‖y‖ := norm_pos_of_mem_upperHalfPlane hyH
      have hd := h.norm_fderiv_le hyH
      have hwy : ‖x‖ * jetWeight b x ≤ 4 * (‖y‖ * jetWeight b y) := by
        unfold jetWeight
        have e1 : ‖x‖ * ‖x‖ ^ (-3 : ℝ) = ‖x‖ ^ (-2 : ℝ) := by
          rw [← Real.rpow_one_add' hr.le (by norm_num)]; norm_num
        have e2 : ‖y‖ * ‖y‖ ^ (-3 : ℝ) = ‖y‖ ^ (-2 : ℝ) := by
          rw [← Real.rpow_one_add' hry.le (by norm_num)]; norm_num
        have e3 : ‖x‖ * ‖x‖ ^ b = ‖x‖ ^ (1 + b) := by
          rw [← Real.rpow_one_add' hr.le (by linarith)]
        have e4 : ‖y‖ * ‖y‖ ^ b = ‖y‖ ^ (1 + b) := by
          rw [← Real.rpow_one_add' hry.le (by linarith)]
        have f1 : ‖x‖ ^ (-2 : ℝ) ≤ ‖y‖ ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hry hyhi (by norm_num)
        have f2 : (‖x‖ / 2) ^ (1 + b) ≤ ‖y‖ ^ (1 + b) :=
          Real.rpow_le_rpow (by positivity) hylo (by linarith)
        have f3 : ‖x‖ ^ (1 + b) ≤ 4 * (‖x‖ / 2) ^ (1 + b) := by
          rw [Real.div_rpow hr.le (by norm_num), mul_div_assoc', le_div_iff₀
            (Real.rpow_pos_of_pos (by norm_num) _)]
          have : (2 : ℝ) ^ (1 + b) ≤ 4 := by
            calc (2 : ℝ) ^ (1 + b) ≤ 2 ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 4 := by norm_num
          nlinarith [Real.rpow_nonneg hr.le (1 + b)]
        rw [mul_add, mul_add, e1, e2, e3, e4]
        nlinarith [Real.rpow_nonneg hr.le (-2 : ℝ)]
      rw [hC, le_div_iff₀ (mul_pos hr hw)]
      calc ‖fderiv ℝ f y‖ * (‖x‖ * jetWeight b x)
          ≤ ‖fderiv ℝ f y‖ * (4 * (‖y‖ * jetWeight b y)) := by gcongr
        _ = 4 * (‖y‖ * ‖fderiv ℝ f y‖ * jetWeight b y) := by ring
        _ ≤ 4 * δ := by linarith
    have hmvt := (convex_segment p x).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fderiv ℝ f) (fun y hy ↦ ((h.differentiableOn y (hseg y hy).1).differentiableAt
        (isOpen_upperHalfPlane.mem_nhds (hseg y hy).1)).hasFDerivAt.hasFDerivWithinAt)
      hderiv (left_mem_segment ℝ p x) (right_mem_segment ℝ p x)
    rw [hfp, sub_zero, hxp, Real.norm_eq_abs] at hmvt
    have hsx : x 0 / √‖x‖ ≤ √(x 0) := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hr), ← Real.sqrt_mul hx0.le]
      calc x 0 = √(x 0 * x 0) := (Real.sqrt_mul_self hx0.le).symm
        _ ≤ √(x 0 * ‖x‖) := Real.sqrt_le_sqrt (by nlinarith)
    have hsr : 0 < √‖x‖ := Real.sqrt_pos.2 hr
    calc |f x| * jetWeight b x * √‖x‖ ≤ C * x 0 * jetWeight b x * √‖x‖ := by gcongr
      _ = 4 * δ * (x 0 / √‖x‖) := by
          rw [hC]
          field_simp
          rw [Real.sq_sqrt hr.le]
      _ ≤ 4 * δ * √(x 0) := by gcongr

/-- The extended sup norm is at most a real bound of the absolute values. -/
theorem supNormOn_le_ofReal {D : Set (ℝ^2)} {g : ℝ^2 → ℝ} {C : ℝ}
    (h : ∀ x ∈ D, |g x| ≤ C) : supNormOn D g ≤ ENNReal.ofReal C :=
  iSup₂_le fun x hx ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (h x hx)

/-- A power sum `∑ c_k |x|^{e_k}` with `e_k - 1/2 ∈ [-3, b]` is at most
`(∑ |c_k|) √|x| (|x|^{-3} + |x|^b)`. -/
theorem sum_mul_rpow_le_sqrt_mul_jetWeight {ι : Type*} (s : Finset ι) (c e : ι → ℝ) {b : ℝ}
    {x : ℝ^2} (hx : 0 < ‖x‖) (he : ∀ k ∈ s, -3 ≤ e k - 1 / 2 ∧ e k - 1 / 2 ≤ b) :
    |∑ k ∈ s, c k * ‖x‖ ^ e k| ≤ (∑ k ∈ s, |c k|) * jetWeight b x * √‖x‖ := by
  have hsplit : ∑ k ∈ s, c k * ‖x‖ ^ e k = √‖x‖ * ∑ k ∈ s, c k * ‖x‖ ^ (e k - 1 / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hx]
    ring_nf
  rw [hsplit, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_mul_rpow_le_jetWeight s c (fun k ↦ e k - 1 / 2) hx he)
    (Real.sqrt_nonneg _)

/-- A small jet times a power sum with exponents in `[-3, b]` is at most `(∑ |c_k|) δ`. -/
theorem IsSmallJet.abs_mul_sum_le {b δ : ℝ} {f : ℝ^2 → ℝ} (h : IsSmallJet b δ f) {ι : Type*}
    (s : Finset ι) (c e : ι → ℝ) (he : ∀ k ∈ s, -3 ≤ e k ∧ e k ≤ b) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) :
    |f x * ∑ k ∈ s, c k * ‖x‖ ^ e k| ≤ (∑ k ∈ s, |c k|) * δ := by
  have hr := norm_pos_of_mem_upperHalfPlane hx
  rw [abs_mul]
  calc |f x| * |∑ k ∈ s, c k * ‖x‖ ^ e k| ≤ |f x| * ((∑ k ∈ s, |c k|) * jetWeight b x) :=
        mul_le_mul_of_nonneg_left (sum_mul_rpow_le_jetWeight s c e hr he) (abs_nonneg _)
    _ = (∑ k ∈ s, |c k|) * (|f x| * jetWeight b x) := by ring
    _ ≤ (∑ k ∈ s, |c k|) * δ :=
        mul_le_mul_of_nonneg_left (h.abs_le hx) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- A small jet vanishing on the axis times `|x₁|^{-1/2}` and a power sum with exponents
`e_k - 1/2 ∈ [-3, b]` is at most `4 (∑ |c_k|) δ` on the quadrant. -/
theorem IsSmallJet.abs_mul_axis_sum_le {b δ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {f : ℝ^2 → ℝ}
    (h : IsSmallJet b δ f) {ι : Type*} (s : Finset ι) (c e : ι → ℝ)
    (he : ∀ k ∈ s, -3 ≤ e k - 1 / 2 ∧ e k - 1 / 2 ≤ b) {x : ℝ^2} (hx : x ∈ quadrant) :
    |f x * (|x 0| ^ (-(1 / 2) : ℝ) * ∑ k ∈ s, c k * ‖x‖ ^ e k)| ≤ 4 * (∑ k ∈ s, |c k|) * δ := by
  have hx0 : 0 < x 0 := hx.1
  have hr := norm_pos_of_mem_upperHalfPlane (quadrant_subset_upperHalfPlane hx)
  have hK : 0 ≤ ∑ k ∈ s, |c k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpow : |x 0| ^ (-(1 / 2) : ℝ) = (√(x 0))⁻¹ := by
    rw [abs_of_pos hx0, Real.rpow_neg hx0.le, Real.sqrt_eq_rpow]
  have hs0 : 0 < √(x 0) := Real.sqrt_pos.2 hx0
  rw [hpow, abs_mul, abs_mul, abs_inv, abs_of_pos hs0]
  calc |f x| * ((√(x 0))⁻¹ * |∑ k ∈ s, c k * ‖x‖ ^ e k|)
      ≤ |f x| * ((√(x 0))⁻¹ * ((∑ k ∈ s, |c k|) * jetWeight b x * √‖x‖)) := by
        gcongr
        exact sum_mul_rpow_le_sqrt_mul_jetWeight s c e hr he
    _ = (∑ k ∈ s, |c k|) * (|f x| * jetWeight b x * √‖x‖) / √(x 0) := by
        field_simp
    _ ≤ (∑ k ∈ s, |c k|) * (4 * δ * √(x 0)) / √(x 0) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.abs_mul_sqrt_le hb0 hb1 hx) hK)
          hs0.le
    _ = 4 * (∑ k ∈ s, |c k|) * δ := by
        field_simp

/-- The decaying weight `φ_i` of (C.3) against a small jet. -/
theorem IsSmallJet.abs_mul_decayWeight_le {b δ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {f : ℝ^2 → ℝ}
    (h : IsSmallJet b δ f) (i : Fin 3)
    (hin : ∀ k : Fin 3, -3 ≤ (decayExponent i (Fin.castLE (by norm_num) k) : ℝ) - 1 / 2 ∧
      (decayExponent i (Fin.castLE (by norm_num) k) : ℝ) - 1 / 2 ≤ b)
    (hout : ∀ k : Fin 2, -3 ≤ (decayExponent i (Fin.natAdd 3 k) : ℝ) ∧
      (decayExponent i (Fin.natAdd 3 k) : ℝ) ≤ b) {x : ℝ^2} (hx : x ∈ quadrant) :
    |f x * decayWeight i x| ≤
      (4 * ∑ k : Fin 3, |(decayCoeff i (Fin.castLE (by norm_num) k) : ℝ)| +
        ∑ k : Fin 2, |(decayCoeff i (Fin.natAdd 3 k) : ℝ)|) * δ := by
  rw [decayWeight, mul_add, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact h.abs_mul_axis_sum_le hb0 hb1 Finset.univ _ _ (fun k _ ↦ hin k) hx
  · exact h.abs_mul_sum_le Finset.univ _ _ (fun k _ ↦ hout k) (quadrant_subset_upperHalfPlane hx)

/-- The growing weight `φ_{g,i}` of (C.4) against a small jet. -/
theorem IsSmallJet.abs_mul_growWeight_le {b δ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {f : ℝ^2 → ℝ}
    (h : IsSmallJet b δ f) (i : Fin 3)
    (hin : ∀ k : Fin 3, -3 ≤ (decayExponent i (Fin.castLE (by norm_num) k) : ℝ) - 1 / 2 ∧
      (decayExponent i (Fin.castLE (by norm_num) k) : ℝ) - 1 / 2 ≤ b)
    (hout : ∀ k : Fin 2, -3 ≤ (decayExponent i (Fin.natAdd 3 k) : ℝ) ∧
      (decayExponent i (Fin.natAdd 3 k) : ℝ) ≤ b)
    (hgrow : ∀ k : Fin 2, -3 ≤ (growWeightExponent i k : ℝ) ∧ (growWeightExponent i k : ℝ) ≤ b)
    {x : ℝ^2} (hx : x ∈ quadrant) :
    |f x * growWeight i x| ≤
      (4 * ∑ k : Fin 3, |(decayCoeff i (Fin.castLE (by norm_num) k) : ℝ)| +
        ∑ k : Fin 2, |(decayCoeff i (Fin.natAdd 3 k) : ℝ)| +
        ∑ k : Fin 2, |(growCoeff i k : ℝ)|) * δ := by
  rw [growWeight, mul_add, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (h.abs_mul_decayWeight_le hb0 hb1 i hin hout hx) ?_)
  exact h.abs_mul_sum_le Finset.univ _ _ (fun k _ ↦ hgrow k) (quadrant_subset_upperHalfPlane hx)

/-- The axis weight `φ₄ = ψ₁ |x₁|^{-1/2}` of (5.25) against a small jet. -/
theorem IsSmallJet.abs_mul_axisWeight_le {b δ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {f : ℝ^2 → ℝ}
    (h : IsSmallJet b δ f)
    (he : ∀ k : Fin 4, -3 ≤ (holderWeightExponent 0 k : ℝ) - 1 / 2 ∧
      (holderWeightExponent 0 k : ℝ) - 1 / 2 ≤ b) {x : ℝ^2} (hx : x ∈ quadrant) :
    |f x * axisWeight x| ≤ 4 * (∑ k : Fin 4, |(holderWeightCoeff 0 k : ℝ)|) * δ := by
  rw [axisWeight, holderWeight, mul_comm (∑ _, _)]
  exact h.abs_mul_axis_sum_le hb0 hb1 Finset.univ _ _ (fun k _ ↦ he k) hx

/-- The exponent ranges of the weights of `ω` for `b = 1/4`. -/
theorem decayExponent_zero_mem :
    (∀ k : Fin 3, -3 ≤ (decayExponent 0 (Fin.castLE (by norm_num) k) : ℝ) - 1 / 2 ∧
      (decayExponent 0 (Fin.castLE (by norm_num) k) : ℝ) - 1 / 2 ≤ 1 / 4) ∧
    (∀ k : Fin 2, -3 ≤ (decayExponent 0 (Fin.natAdd 3 k) : ℝ) ∧
      (decayExponent 0 (Fin.natAdd 3 k) : ℝ) ≤ 1 / 4) ∧
    (∀ k : Fin 2, -3 ≤ (growWeightExponent 0 k : ℝ) ∧ (growWeightExponent 0 k : ℝ) ≤ 1 / 4) ∧
    (∀ k : Fin 4, -3 ≤ (holderWeightExponent 0 k : ℝ) - 1 / 2 ∧
      (holderWeightExponent 0 k : ℝ) - 1 / 2 ≤ 1 / 4) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;>
    norm_num [decayExponent, growWeightExponent, holderWeightExponent]

/-- The exponent ranges of the weights of `η` and `ξ` for `b = 1/2`. -/
theorem decayExponent_succ_mem (i : Fin 2) :
    (∀ k : Fin 3, -3 ≤ (decayExponent i.succ (Fin.castLE (by norm_num) k) : ℝ) - 1 / 2 ∧
      (decayExponent i.succ (Fin.castLE (by norm_num) k) : ℝ) - 1 / 2 ≤ 1 / 2) ∧
    (∀ k : Fin 2, -3 ≤ (decayExponent i.succ (Fin.natAdd 3 k) : ℝ) ∧
      (decayExponent i.succ (Fin.natAdd 3 k) : ℝ) ≤ 1 / 2) ∧
    (∀ k : Fin 2, -3 ≤ (growWeightExponent i.succ k : ℝ) ∧
      (growWeightExponent i.succ k : ℝ) ≤ 1 / 2) ∧
    (∀ k : Fin 4, -3 ≤ (holderWeightExponent i.succ k : ℝ) - 1 / 2 ∧
      (holderWeightExponent i.succ k : ℝ) - 1 / 2 ≤ 1 / 2) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases i <;> fin_cases k <;>
    norm_num [decayExponent, growWeightExponent, holderWeightExponent, growExponent]

/-- The derivative of a power sum is at most `∑ |c_k| |p_k| |x|^{p_k - 1}`. -/
theorem norm_sum_smul_innerSL_le {ι : Type*} (s : Finset ι) (c p : ι → ℝ) {x : ℝ^2}
    (hx : 0 < ‖x‖) :
    ‖∑ k ∈ s, (c k * (p k * ‖x‖ ^ (p k - 2))) • innerSL ℝ x‖ ≤
      ∑ k ∈ s, |c k| * |p k| * ‖x‖ ^ (p k - 1) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hx.le _)]
  have : ‖x‖ ^ (p k - 2) * ‖x‖ = ‖x‖ ^ (p k - 1) := by
    rw [← Real.rpow_add_one hx.ne']
    ring_nf
  exact le_of_eq (by rw [← this]; ring)

/-- **The Hölder terms.** For a small jet and Hölder weight exponents with
`p_k - 1/2 ∈ [-3, b]`, the weighted Hölder seminorm `[f ψ_i]_{C_{g_i}}` over the quadrant is at
most `(2√3 + 1) (K₁ + K₂) (1 + g_i(0, 1)) δ` with `K₁ = ∑ |c_k|` and `K₂ = ∑ |c_k| |p_k|`.
Proof: `f ψ_i` is at most `(K₁ + K₂) δ |x|^{1/2}` and its gradient at most
`(K₁ + K₂) δ |x|^{-1/2}`; the scale-invariant Hölder bound on the convex quadrant and
`g_i(h) |h|^{1/2} ≤ 1 + g_i(0, 1)` give the seminorm. -/
theorem IsSmallJet.weightedHolder_le {b δ : ℝ} {f : ℝ^2 → ℝ} (h : IsSmallJet b δ f)
    (i : Fin 3)
    (he : ∀ k : Fin 4, -3 ≤ (holderWeightExponent i k : ℝ) - 1 / 2 ∧
      (holderWeightExponent i k : ℝ) - 1 / 2 ≤ b) :
    weightedHolder i f ≤ ENNReal.ofReal ((2 * 3 ^ (1 / 2 : ℝ) + 1) *
      ((∑ k : Fin 4, |(holderWeightCoeff i k : ℝ)|) +
        ∑ k : Fin 4, |(holderWeightCoeff i k : ℝ)| * |(holderWeightExponent i k : ℝ)|) * δ *
      (1 + holderGap i (EuclideanSpace.single 1 1))) := by
  set c : Fin 4 → ℝ := fun k ↦ (holderWeightCoeff i k : ℝ)
  set p : Fin 4 → ℝ := fun k ↦ (holderWeightExponent i k : ℝ)
  set K₁ := ∑ k : Fin 4, |c k|
  set K₂ := ∑ k : Fin 4, |c k| * |p k|
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hK₂ : 0 ≤ K₂ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hδ := h.nonneg
  have hψ (x : ℝ^2) : holderWeight i x = ∑ k : Fin 4, c k * ‖x‖ ^ p k := rfl
  set F' : ℝ^2 → ℝ^2 →L[ℝ] ℝ := fun x ↦
    f x • (∑ k : Fin 4, (c k * (p k * ‖x‖ ^ (p k - 2))) • innerSL ℝ x) +
      holderWeight i x • fderiv ℝ f x
  have hF : ∀ x ∈ quadrant, HasFDerivWithinAt (fun x ↦ f x * holderWeight i x) (F' x)
      quadrant x := by
    intro x hx
    have hxH := quadrant_subset_upperHalfPlane hx
    have hx0 : x ≠ 0 := norm_pos_iff.1 (norm_pos_of_mem_upperHalfPlane hxH)
    have hf : HasFDerivAt f (fderiv ℝ f x) x :=
      ((h.differentiableOn x hxH).differentiableAt
        (isOpen_upperHalfPlane.mem_nhds hxH)).hasFDerivAt
    have hw := PDE.Analysis.Radial.hasFDerivAt_sum_mul_norm_rpow Finset.univ c p hx0
    exact (hf.mul hw).hasFDerivWithinAt
  -- the weight `ψ_i` is at most `K₁ √|x|` times the jet weight
  have hmono : ∀ x ∈ quadrant, |holderWeight i x| ≤ K₁ * jetWeight b x * √‖x‖ := by
    intro x hx
    exact sum_mul_rpow_le_sqrt_mul_jetWeight Finset.univ c p
      (norm_pos_of_mem_upperHalfPlane (quadrant_subset_upperHalfPlane hx)) (fun k _ ↦ he k)
  -- so the product `f ψ_i` is `O(δ |x|^{1/2})`
  have hval : ∀ x ∈ quadrant, ‖f x * holderWeight i x‖ ≤ ((K₁ + K₂) * δ) * √‖x‖ := by
    intro x hx
    have hxH := quadrant_subset_upperHalfPlane hx
    rw [Real.norm_eq_abs, abs_mul]
    calc |f x| * |holderWeight i x| ≤ |f x| * (K₁ * jetWeight b x * √‖x‖) :=
          mul_le_mul_of_nonneg_left (hmono x hx) (abs_nonneg _)
      _ = K₁ * (|f x| * jetWeight b x) * √‖x‖ := by ring
      _ ≤ K₁ * δ * √‖x‖ := by gcongr; exact h.abs_le hxH
      _ ≤ ((K₁ + K₂) * δ) * √‖x‖ := by gcongr; linarith
  -- and its gradient is `O(δ |x|^{-1/2})`, by the product rule and the two parts of the jet bound
  have hder : ∀ x ∈ quadrant, ‖F' x‖ * √‖x‖ ≤ (K₁ + K₂) * δ := by
    intro x hx
    have hxH := quadrant_subset_upperHalfPlane hx
    have hr := norm_pos_of_mem_upperHalfPlane hxH
    have hsr : √‖x‖ * √‖x‖ = ‖x‖ := Real.mul_self_sqrt hr.le
    have hDψ := norm_sum_smul_innerSL_le Finset.univ c p hr
    have hK₂w : (∑ k : Fin 4, |c k| * |p k| * ‖x‖ ^ (p k - 1)) * √‖x‖ ≤ K₂ * jetWeight b x := by
      have hsum : (∑ k : Fin 4, |c k| * |p k| * ‖x‖ ^ (p k - 1)) * √‖x‖ =
          ∑ k : Fin 4, (|c k| * |p k|) * ‖x‖ ^ (p k - 1 / 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hr]
        ring_nf
      rw [hsum]
      have := sum_mul_rpow_le_jetWeight Finset.univ (fun k ↦ |c k| * |p k|)
        (fun k ↦ p k - 1 / 2) hr (fun k _ ↦ he k)
      simp only [abs_mul, abs_abs] at this
      exact (le_abs_self _).trans this
    calc ‖F' x‖ * √‖x‖ ≤ (|f x| * (∑ k : Fin 4, |c k| * |p k| * ‖x‖ ^ (p k - 1)) +
          |holderWeight i x| * ‖fderiv ℝ f x‖) * √‖x‖ := by
          gcongr
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hDψ (abs_nonneg _)
          · rw [norm_smul, Real.norm_eq_abs]
      _ = |f x| * ((∑ k : Fin 4, |c k| * |p k| * ‖x‖ ^ (p k - 1)) * √‖x‖) +
          |holderWeight i x| * ‖fderiv ℝ f x‖ * √‖x‖ := by ring
      _ ≤ |f x| * (K₂ * jetWeight b x) +
          K₁ * jetWeight b x * √‖x‖ * ‖fderiv ℝ f x‖ * √‖x‖ := by
          gcongr
          exact hmono x hx
      _ = K₂ * (|f x| * jetWeight b x) +
          K₁ * ((√‖x‖ * √‖x‖) * ‖fderiv ℝ f x‖ * jetWeight b x) := by ring
      _ = K₂ * (|f x| * jetWeight b x) + K₁ * (‖x‖ * ‖fderiv ℝ f x‖ * jetWeight b x) := by
          rw [hsr]
      _ ≤ K₂ * δ + K₁ * δ := by
          gcongr
          · exact h.abs_le hxH
          · exact h.norm_fderiv_le hxH
      _ = (K₁ + K₂) * δ := by ring
  have hd : ∀ y ∈ quadrant, DifferentiableAt ℝ (fun x ↦ f x * holderWeight i x) y :=
    fun y hy ↦ ((hF y hy).hasFDerivAt (isOpen_quadrant.mem_nhds hy)).differentiableAt
  have hH : ∀ y ∈ quadrant, ‖f y * holderWeight i y‖ ≤ ((K₁ + K₂) * δ) * ‖y‖ ^ (1 / 2 : ℝ) :=
    fun y hy ↦ by
      rw [← Real.sqrt_eq_rpow]
      exact hval y hy
  have hH' : ∀ y ∈ quadrant, y ≠ 0 → ‖fderiv ℝ (fun x ↦ f x * holderWeight i x) y‖ ≤
      ((K₁ + K₂) * δ) * ‖y‖ ^ ((1 / 2 : ℝ) - 1) := by
    intro y hy hy0
    rw [((hF y hy).hasFDerivAt (isOpen_quadrant.mem_nhds hy)).fderiv]
    have hr : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hs : 0 < √‖y‖ := Real.sqrt_pos.2 hr
    have hpow : ‖y‖ ^ ((1 / 2 : ℝ) - 1) = (√‖y‖)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hr.le,
        ← Real.sqrt_eq_rpow]
    rw [hpow, ← div_eq_mul_inv, le_div_iff₀ hs]
    exact hder y hy
  -- the scale-invariant Hölder bound on the convex quadrant, with the gap weight `g_i`
  have := HolderSpace.weightedSeminorm_le_of_rpow_bounds convex_quadrant
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hd hH hH'
    (g := holderGap i) fun h _ ↦ holderGap_mul_rpow_le i h
  refine this.trans (le_of_eq ?_)
  congr 1
  ring

/-- The strain kernel is at most `(1/2) |y|^{-2}`. -/
theorem abs_strainKernel_le_half (y : ℝ^2) : |strainKernel y| ≤ 1 / 2 * ‖y‖ ^ (-2 : ℝ) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [strainKernel]
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hprod : |y 0 * y 1| ≤ ‖y‖ ^ 2 / 2 := by
    rw [hsq, abs_mul]
    nlinarith [sq_abs (y 0), sq_abs (y 1), sq_nonneg (|y 0| - |y 1|)]
  rw [strainKernel, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖y‖ ^ 4),
    Real.rpow_neg hr.le, Real.rpow_two]
  rw [div_le_iff₀ (by positivity)]
  calc |y 0 * y 1| ≤ ‖y‖ ^ 2 / 2 := hprod
    _ = 1 / 2 * (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 4 := by field_simp

/-- The strain majorant `|y|^{-2} / (|y|^{-3} + |y|^b)` is at most `2^{2+b} (1 + |y|)^{-(2+b)}`. -/
theorem rpow_div_jetWeight_le {b : ℝ} (hb : 0 < b) (y : ℝ^2) :
    ‖y‖ ^ (-2 : ℝ) / jetWeight b y ≤ 2 ^ (2 + b) * (1 + ‖y‖) ^ (-(2 + b)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [norm_zero, jetWeight]
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), Real.zero_rpow hb.ne',
      zero_div]
    positivity
  set r := ‖y‖ with hr_def
  have hr : 0 < r := norm_pos_iff.2 hy
  have hq : 0 < 2 + b := by linarith
  have hkey : 2 ^ (2 + b) * (1 + r) ^ (-(2 + b)) = (2 / (1 + r)) ^ (2 + b) := by
    rw [Real.div_rpow (by norm_num) (by positivity), Real.rpow_neg (by positivity),
      div_eq_mul_inv]
  rw [hkey]
  have hw : jetWeight b y = r ^ (-3 : ℝ) + r ^ b := rfl
  rw [hw]
  rcases le_total r 1 with h1 | h1
  · have hle : r ^ (-2 : ℝ) / (r ^ (-3 : ℝ) + r ^ b) ≤ r := by
      rw [div_le_iff₀ (by positivity)]
      have : r ^ (-2 : ℝ) = r * r ^ (-3 : ℝ) := by
        rw [← Real.rpow_one_add' hr.le (by norm_num)]; norm_num
      rw [this]
      nlinarith [Real.rpow_nonneg hr.le b]
    have hge : 1 ≤ (2 / (1 + r)) ^ (2 + b) :=
      Real.one_le_rpow (by rw [le_div_iff₀ (by positivity)]; linarith) hq.le
    linarith
  · have hle : r ^ (-2 : ℝ) / (r ^ (-3 : ℝ) + r ^ b) ≤ (1 / r) ^ (2 + b) := by
      calc r ^ (-2 : ℝ) / (r ^ (-3 : ℝ) + r ^ b) ≤ r ^ (-2 : ℝ) / r ^ b :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hr.le _) (Real.rpow_pos_of_pos hr _)
              (le_add_of_nonneg_left (Real.rpow_nonneg hr.le _))
        _ = (1 / r) ^ (2 + b) := by
            rw [← Real.rpow_sub hr, Real.div_rpow zero_le_one hr.le, Real.one_rpow, one_div,
              ← Real.rpow_neg hr.le]
            ring_nf
    have hge : (1 / r) ^ (2 + b) ≤ (2 / (1 + r)) ^ (2 + b) :=
      Real.rpow_le_rpow (by positivity)
        (by rw [div_le_div_iff₀ hr (by positivity)]; linarith) hq.le
    linarith

/-- The strain majorant is integrable for `b > 0`. -/
theorem integrable_rpow_div_jetWeight {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ^2 ↦ ‖y‖ ^ (-2 : ℝ) / jetWeight b y) := by
  have hint : Integrable (fun y : ℝ^2 ↦ 2 ^ (2 + b) * (1 + ‖y‖) ^ (-(2 + b))) :=
    (integrable_one_add_norm (by simp; linarith)).const_mul _
  have hmeas : Measurable fun y : ℝ^2 ↦ ‖y‖ ^ (-2 : ℝ) / jetWeight b y :=
    (measurable_norm.pow_const _).div
      ((measurable_norm.pow_const _).add (measurable_norm.pow_const _))
  refine hint.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  have hw : 0 ≤ jetWeight b y :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hw)]
  exact rpow_div_jetWeight_le hb y

/-- The open quadrant is measurable. -/
theorem measurableSet_quadrant : MeasurableSet quadrant :=
  (measurableSet_lt measurable_const (EuclideanSpace.proj 0).continuous.measurable).inter
    (measurableSet_lt measurable_const (EuclideanSpace.proj 1).continuous.measurable)

/-- **The strain functionals.** If `|g| (|y|^{-3} + |y|^b) ≤ δ` on the quadrant, then
`|c_ω(g)| ≤ (2/π) (∫ |y|^{-2} / (|y|^{-3} + |y|^b)) δ`. Proof: `|f_*| ≤ |y|^{-2}/2`, so the
integrand of `c_ω(g)` is at most `δ/2` times the integrable majorant. -/
theorem abs_strainAtOrigin_le {g : ℝ^2 → ℝ} {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (hg : ∀ y ∈ quadrant, |g y| * jetWeight b y ≤ δ) :
    |strainAtOrigin g| ≤ 2 / Real.pi * (∫ y, ‖y‖ ^ (-2 : ℝ) / jetWeight b y) * δ := by
  set I := ∫ y, ‖y‖ ^ (-2 : ℝ) / jetWeight b y
  have hmaj := integrable_rpow_div_jetWeight hb
  have hpoint : ∀ y ∈ quadrant,
      ‖strainKernel y * g y‖ ≤ 1 / 2 * δ * (‖y‖ ^ (-2 : ℝ) / jetWeight b y) := by
    intro y hy
    have hr := norm_pos_of_mem_upperHalfPlane (quadrant_subset_upperHalfPlane hy)
    have hw := jetWeight_pos b hr
    rw [Real.norm_eq_abs, abs_mul]
    have hgy : |g y| ≤ δ / jetWeight b y := by rw [le_div_iff₀ hw]; exact hg y hy
    calc |strainKernel y| * |g y| ≤ (1 / 2 * ‖y‖ ^ (-2 : ℝ)) * (δ / jetWeight b y) :=
          mul_le_mul (abs_strainKernel_le_half y) hgy (abs_nonneg _) (by positivity)
      _ = 1 / 2 * δ * (‖y‖ ^ (-2 : ℝ) / jetWeight b y) := by ring
  have hset : ∫ y in quadrant, ‖y‖ ^ (-2 : ℝ) / jetWeight b y ≤ I :=
    setIntegral_le_integral hmaj (Filter.Eventually.of_forall fun y ↦
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)))
  have hI : ∫ y in quadrant, ‖strainKernel y * g y‖ ≤ 1 / 2 * δ * I := by
    calc ∫ y in quadrant, ‖strainKernel y * g y‖
        ≤ ∫ y in quadrant, 1 / 2 * δ * (‖y‖ ^ (-2 : ℝ) / jetWeight b y) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((Integrable.integrableOn hmaj).const_mul _)
            ((ae_restrict_iff' measurableSet_quadrant).2 (Filter.Eventually.of_forall hpoint))
      _ = 1 / 2 * δ * ∫ y in quadrant, ‖y‖ ^ (-2 : ℝ) / jetWeight b y := integral_const_mul _ _
      _ ≤ 1 / 2 * δ * I := by gcongr
  rw [strainAtOrigin, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi)]
  calc 4 / Real.pi * |∫ y in quadrant, strainKernel y * g y|
      ≤ 4 / Real.pi * ∫ y in quadrant, ‖strainKernel y * g y‖ := by
        gcongr
        exact (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)
    _ ≤ 4 / Real.pi * (1 / 2 * δ * I) := by gcongr
    _ = 2 / Real.pi * I * δ := by ring

/-- The jet exponents `b` of the components: `1/4` for `ω` and `1/2` for `η` and `ξ`. -/
def jetExponent : Fin 3 → ℝ :=
  ![1 / 4, 1 / 2, 1 / 2]

/-- The jet exponents lie in `(0, 1]`. -/
theorem jetExponent_mem (i : Fin 3) : 0 < jetExponent i ∧ jetExponent i ≤ 1 := by
  fin_cases i <;> norm_num [jetExponent]

/-- A perturbation state with small jets: each component is a small jet for its exponent
(`jetExponent`) and bound `δ`, and the Taylor coefficients `η_xy(0)` and `ω_xy(0)` vanish. -/
structure IsSmallState (δ : ℝ) (W : PerturbationState) : Prop where
  /-- Each component is a small jet. -/
  component : ∀ i, IsSmallJet (jetExponent i) δ (W.component i)
  /-- `η_xy(0) = 0`. -/
  mixed_eta : mixedDerivAtOrigin W.eta = 0
  /-- `ω_xy(0) = 0`. -/
  mixed_omega : mixedDerivAtOrigin W.omega = 0

/-- The exponent ranges of every weight of the component `i` for its jet exponent. -/
theorem exponents_mem (i : Fin 3) :
    (∀ k : Fin 3, -3 ≤ (decayExponent i (Fin.castLE (by norm_num) k) : ℝ) - 1 / 2 ∧
      (decayExponent i (Fin.castLE (by norm_num) k) : ℝ) - 1 / 2 ≤ jetExponent i) ∧
    (∀ k : Fin 2, -3 ≤ (decayExponent i (Fin.natAdd 3 k) : ℝ) ∧
      (decayExponent i (Fin.natAdd 3 k) : ℝ) ≤ jetExponent i) ∧
    (∀ k : Fin 2, -3 ≤ (growWeightExponent i k : ℝ) ∧
      (growWeightExponent i k : ℝ) ≤ jetExponent i) ∧
    (∀ k : Fin 4, -3 ≤ (holderWeightExponent i k : ℝ) - 1 / 2 ∧
      (holderWeightExponent i k : ℝ) - 1 / 2 ≤ jetExponent i) := by
  fin_cases i
  · simpa [jetExponent] using decayExponent_zero_mem
  · simpa [jetExponent] using decayExponent_succ_mem 0
  · simpa [jetExponent] using decayExponent_succ_mem 1

/-- The constant of the decaying weight of the component `i`. -/
def decayConstant (i : Fin 3) : ℝ :=
  4 * ∑ k : Fin 3, |(decayCoeff i (Fin.castLE (by norm_num) k) : ℝ)| +
    ∑ k : Fin 2, |(decayCoeff i (Fin.natAdd 3 k) : ℝ)|

/-- The constant of the growing weight of the component `i`. -/
def growConstant (i : Fin 3) : ℝ :=
  decayConstant i + ∑ k : Fin 2, |(growCoeff i k : ℝ)|

/-- The constant of the Hölder seminorm of the component `i`. -/
def holderConstant (i : Fin 3) : ℝ :=
  (2 * 3 ^ (1 / 2 : ℝ) + 1) * ((∑ k : Fin 4, |(holderWeightCoeff i k : ℝ)|) +
    ∑ k : Fin 4, |(holderWeightCoeff i k : ℝ)| * |(holderWeightExponent i k : ℝ)|) *
    (1 + holderGap i (EuclideanSpace.single 1 1))

/-- The constant of the axis weight. -/
def axisConstant : ℝ :=
  4 * ∑ k : Fin 4, |(holderWeightCoeff 0 k : ℝ)|

/-- The constant of the strain functionals for the exponent `b`. -/
def strainConstant (b : ℝ) : ℝ :=
  2 / Real.pi * ∫ y : ℝ^2, ‖y‖ ^ (-2 : ℝ) / jetWeight b y

/-- The decay constants are nonnegative. -/
theorem decayConstant_nonneg (i : Fin 3) : 0 ≤ decayConstant i := by
  unfold decayConstant; positivity

/-- The growth constants are nonnegative. -/
theorem growConstant_nonneg (i : Fin 3) : 0 ≤ growConstant i := by
  unfold growConstant; have := decayConstant_nonneg i; positivity

/-- The Hölder constants are nonnegative. -/
theorem holderConstant_nonneg (i : Fin 3) : 0 ≤ holderConstant i := by
  have hq : ∀ j, 0 < (holderGapCoeff i j : ℝ) := holderGapCoeff_pos i
  have := anisotropicWeight_nonneg hq (EuclideanSpace.single 1 1)
  unfold holderConstant
  change 0 ≤ (2 * 3 ^ (1 / 2 : ℝ) + 1) * (_ + _) * (1 + anisotropicWeight _ _)
  positivity

/-- The axis constant is nonnegative. -/
theorem axisConstant_nonneg : 0 ≤ axisConstant := by
  unfold axisConstant; positivity

/-- The strain constants are nonnegative. -/
theorem strainConstant_nonneg (b : ℝ) : 0 ≤ strainConstant b := by
  unfold strainConstant
  refine mul_nonneg (by positivity) (integral_nonneg fun y ↦ ?_)
  exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))

/-- The total constant of the domination of `E₄`. -/
def energyConstant : ℝ :=
  ∑ i : Fin 3, (decayConstant i + growConstant i + holderConstant i) + axisConstant +
    (holderConstant 0 + 2 * axisConstant) +
    (strainConstant (1 / 4) + strainConstant (1 / 2))

section Bounds

variable {δ : ℝ} {W : PerturbationState}

/-- The bound of a small state is nonnegative. -/
theorem IsSmallState.nonneg (h : IsSmallState δ W) : 0 ≤ δ := (h.component 0).nonneg

private theorem ofReal_le_energyConstant (hδ : 0 ≤ δ) {K : ℝ} (hK : K ≤ energyConstant) :
    ENNReal.ofReal (K * δ) ≤ ENNReal.ofReal (energyConstant * δ) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK hδ)

/-- The decaying component norm at its printed weight is bounded by the first jet price. -/
theorem IsSmallJet.weightedNorm_decay_le (i : Fin 3) {f : ℝ^2 → ℝ}
    (h : IsSmallJet (jetExponent i) δ f) :
    weightedNorm f (decayWeight i) ≤ ENNReal.ofReal (decayConstant i * δ) := by
  obtain ⟨hin, hout, -, -⟩ := exponents_mem i
  obtain ⟨hb0, hb1⟩ := jetExponent_mem i
  exact supNormOn_le_ofReal fun x hx ↦
    h.abs_mul_decayWeight_le hb0.le hb1 i hin hout hx

/-- The growing component norm at its printed weight is bounded by the same first jet price. -/
theorem IsSmallJet.weightedNorm_grow_le (i : Fin 3) {f : ℝ^2 → ℝ}
    (h : IsSmallJet (jetExponent i) δ f) :
    weightedNorm f (growWeight i) ≤ ENNReal.ofReal (growConstant i * δ) := by
  obtain ⟨hin, hout, hgrow, -⟩ := exponents_mem i
  obtain ⟨hb0, hb1⟩ := jetExponent_mem i
  refine supNormOn_le_ofReal fun x hx ↦ ?_
  have := h.abs_mul_growWeight_le hb0.le hb1 i hin hout hgrow hx
  rw [growConstant, decayConstant]
  linarith

/-- The printed Hölder seminorm of the component is bounded by its first jet price. -/
theorem IsSmallJet.weightedHolder_component_le (i : Fin 3) {f : ℝ^2 → ℝ}
    (h : IsSmallJet (jetExponent i) δ f) :
    weightedHolder i f ≤ ENNReal.ofReal (holderConstant i * δ) := by
  obtain ⟨-, -, -, he⟩ := exponents_mem i
  refine (h.weightedHolder_le i he).trans (le_of_eq ?_)
  rw [holderConstant]
  ring_nf

private theorem weightedNorm_axis_le (h : IsSmallState δ W) :
    weightedNorm W.omega axisWeight ≤ ENNReal.ofReal (axisConstant * δ) := by
  obtain ⟨-, -, -, he⟩ := exponents_mem 0
  obtain ⟨hb0, hb1⟩ := jetExponent_mem 0
  exact supNormOn_le_ofReal fun x hx ↦ (h.component 0).abs_mul_axisWeight_le hb0.le hb1 he hx

private theorem abs_scalarFunctional_le (h : IsSmallState δ W) (k : Fin 6) :
    |scalarFunctional W W k| ≤
      (strainConstant (1 / 4) + strainConstant (1 / 2)) * δ := by
  have hδ := h.nonneg
  have hω : IsSmallJet (1 / 4) δ W.omega := by simpa [jetExponent] using h.component 0
  have hη : IsSmallJet (1 / 2) δ W.eta := by simpa [jetExponent] using h.component 1
  have h₁ := strainConstant_nonneg (1 / 4)
  have h₂ := strainConstant_nonneg (1 / 2)
  have hcut {g : ℝ^2 → ℝ} {b : ℝ} (hg : IsSmallJet b δ g) :
      ∀ y ∈ quadrant, |g y * odeCutoff y| * jetWeight b y ≤ δ := fun y hy ↦ by
    have hw := jetWeight_pos b (norm_pos_of_mem_upperHalfPlane (quadrant_subset_upperHalfPlane hy))
    rw [abs_mul]
    calc |g y| * |odeCutoff y| * jetWeight b y ≤ |g y| * 1 * jetWeight b y := by
          gcongr
          exact abs_odeCutoff_le_one y
      _ ≤ δ := by rw [mul_one]; exact hg.abs_le (quadrant_subset_upperHalfPlane hy)
  have hplain {g : ℝ^2 → ℝ} {b : ℝ} (hg : IsSmallJet b δ g) :
      ∀ y ∈ quadrant, |g y| * jetWeight b y ≤ δ := fun y hy ↦
    hg.abs_le (quadrant_subset_upperHalfPlane hy)
  have hs₁ : 0 ≤ strainConstant (1 / 2) * δ := mul_nonneg h₂ hδ
  have hs₂ : 0 ≤ strainConstant (1 / 4) * δ := mul_nonneg h₁ hδ
  fin_cases k
  · have : |strainAtOrigin (fun x ↦ W.omega x * odeCutoff x)| ≤ strainConstant (1 / 4) * δ :=
      abs_strainAtOrigin_le (by norm_num) hδ (hcut hω)
    change |strainAtOrigin (fun x ↦ W.omega x * odeCutoff x)| ≤ _
    linarith
  · have : |strainAtOrigin (fun x ↦ W.eta x * odeCutoff x)| ≤ strainConstant (1 / 2) * δ :=
      abs_strainAtOrigin_le (by norm_num) hδ (hcut hη)
    change |strainAtOrigin (fun x ↦ W.eta x * odeCutoff x)| ≤ _
    linarith
  · have : |strainAtOrigin W.omega| ≤ strainConstant (1 / 4) * δ :=
      abs_strainAtOrigin_le (by norm_num) hδ (hplain hω)
    change |strainAtOrigin W.omega| ≤ _
    linarith
  · have : |strainAtOrigin W.eta| ≤ strainConstant (1 / 2) * δ :=
      abs_strainAtOrigin_le (by norm_num) hδ (hplain hη)
    change |strainAtOrigin W.eta| ≤ _
    linarith
  · change |mixedDerivAtOrigin W.eta| ≤ _
    rw [h.mixed_eta, abs_zero]
    positivity
  · change |mixedDerivAtOrigin W.omega| ≤ _
    rw [h.mixed_omega, abs_zero]
    positivity

end Bounds

/-- **The initial energy from weighted jet bounds.** There is a constant `C` such that every
perturbation state with small jets of bound `δ` (`IsSmallState δ W`) has `E₄(W, W) ≤ C δ`. It
reduces the smallness of the initial energy to pointwise bounds. Proof: each term of `E₁`, `E₂`,
`E₃` and each scalar is bounded by its own constant times `δ`, and `energyConstant` dominates
all of them; the two Taylor coefficients vanish. -/
theorem energy₄_le_of_isSmallState {δ : ℝ} {W : PerturbationState} (h : IsSmallState δ W) :
    energy₄ W W ≤ ENNReal.ofReal (energyConstant * δ) := by
  have hδ := h.nonneg
  have hd := decayConstant_nonneg
  have hg := growConstant_nonneg
  have hh := holderConstant_nonneg
  have ha := axisConstant_nonneg
  have hs₁ := strainConstant_nonneg (1 / 4)
  have hs₂ := strainConstant_nonneg (1 / 2)
  have hsum (i : Fin 3) : decayConstant i + growConstant i + holderConstant i ≤
      ∑ j : Fin 3, (decayConstant j + growConstant j + holderConstant j) :=
    Finset.single_le_sum (f := fun j ↦ decayConstant j + growConstant j + holderConstant j)
      (fun j _ ↦ by have := hd j; have := hg j; have := hh j; positivity) (Finset.mem_univ i)
  have hpieceD (i : Fin 3) : decayConstant i ≤ energyConstant := by
    have := hsum i; have := hg i; have := hh i; unfold energyConstant; linarith [hh 0]
  have hpieceG (i : Fin 3) : growConstant i ≤ energyConstant := by
    have := hsum i; have := hd i; have := hh i; unfold energyConstant; linarith [hh 0]
  have hpieceH (i : Fin 3) : holderConstant i ≤ energyConstant := by
    have := hsum i; have := hd i; have := hg i; unfold energyConstant; linarith [hh 0]
  -- E₁
  have hE₁ : energy₁ W ≤ ENNReal.ofReal (energyConstant * δ) := by
    refine max_le (iSup_le fun i ↦ ((h.component i).weightedNorm_decay_le i).trans
      (ofReal_le_energyConstant hδ (hpieceD i))) ?_
    have hholder := (h.component 0).weightedHolder_component_le 0
    have haxis := weightedNorm_axis_le h
    calc ENNReal.ofReal (1 / (holderCoupling : ℝ)) *
          max (weightedHolder 0 W.omega) (ENNReal.ofReal √2 * weightedNorm W.omega axisWeight)
        ≤ ENNReal.ofReal 1 * max (ENNReal.ofReal (holderConstant 0 * δ))
            (ENNReal.ofReal √2 * ENNReal.ofReal (axisConstant * δ)) := by
          gcongr
          · norm_num [holderCoupling]
          · exact hholder
      _ ≤ ENNReal.ofReal (energyConstant * δ) := by
          rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          refine max_le (ofReal_le_energyConstant hδ (hpieceH 0)) ?_
          rw [← mul_assoc]
          refine ofReal_le_energyConstant hδ ?_
          have : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          unfold energyConstant
          linarith [hh 0, mul_le_mul_of_nonneg_right this ha,
            Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦
              add_nonneg (add_nonneg (hd j) (hg j)) (hh j))]
  -- E₂
  have hE₂ : energy₂ W ≤ ENNReal.ofReal (energyConstant * δ) := by
    refine max_le hE₁ (iSup_le fun i ↦ ?_)
    calc ENNReal.ofReal (holderScale i) * weightedHolder i (W.component i)
        ≤ ENNReal.ofReal 1 * ENNReal.ofReal (holderConstant i * δ) := by
          gcongr
          · fin_cases i <;> norm_num [holderScale]
          · exact (h.component i).weightedHolder_component_le i
      _ ≤ _ := by rw [ENNReal.ofReal_one, one_mul]; exact ofReal_le_energyConstant hδ (hpieceH i)
  -- E₃
  have hE₃ : energy₃ W ≤ ENNReal.ofReal (energyConstant * δ) := by
    refine max_le hE₂ (iSup_le fun i ↦ ?_)
    calc ENNReal.ofReal (growScale i) * weightedNorm (W.component i) (growWeight i)
        ≤ ENNReal.ofReal 1 * ENNReal.ofReal (growConstant i * δ) := by
          gcongr
          · fin_cases i <;> norm_num [growScale]
          · exact (h.component i).weightedNorm_grow_le i
      _ ≤ _ := by rw [ENNReal.ofReal_one, one_mul]; exact ofReal_le_energyConstant hδ (hpieceG i)
  -- the scalar part
  have hS : scalarEnergy W W ≤ ENNReal.ofReal (energyConstant * δ) := by
    refine iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_
    have hscale : 1 ≤ (scalarScale k : ℝ) := by fin_cases k <;> norm_num [scalarScale]
    have habs := abs_scalarFunctional_le h k
    calc |scalarFunctional W W k| / scalarScale k ≤ |scalarFunctional W W k| :=
          div_le_self (abs_nonneg _) hscale
      _ ≤ (strainConstant (1 / 4) + strainConstant (1 / 2)) * δ := habs
      _ ≤ energyConstant * δ := by
          gcongr
          unfold energyConstant
          nlinarith [ha, hh 0, Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦
            add_nonneg (add_nonneg (hd j) (hg j)) (hh j))]
  exact max_le hE₃ hS

end Boussinesq.BoundaryBlowup
