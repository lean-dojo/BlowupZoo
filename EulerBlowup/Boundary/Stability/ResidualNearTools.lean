/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.NearBounds
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Tools for the near bounds of the residual

## Motivation

The comparisons near the origin need near bounds of many concrete factors. From which simple
facts about a function, such as a gradient bound, vanishing on the axis or a limit at the
origin, do its near bounds follow? (step 4 of the Euler outline, the comparisons of Part I,
Section 6.4.5; question `bb-euler`)

## The idea

Criteria for the near bounds `IsNearBound` of the factors of the residual comparison near the
origin, on the closed quadrant without the wall inside `|x| ≤ 3/2`. A function that vanishes on
the vertical axis is integrated along the horizontal segment from the foot `(0, x₁)`, whose
points have norm at most `|x|`; a function with a limit at the origin is integrated along the
ray from the origin.

## Main results

* `IsNearBound.congr_near`: near bounds depend only on the values inside `|x| ≤ 3/2`;
* `abs_le_mul_pow_of_axis`: a function vanishing on the vertical axis with `‖Dg‖ ≤ K |x|^m` is at
  most `K |x|^m x₀` (mean value inequality from the foot `(0, x₁)`), and `IsNearBound.of_axis`, the
  near bounds of order `p` from `‖Dg‖ ≤ K |x|^{p - 1/2}` and the vanishing on the axis (with the
  forms `abs_le_mul_of_axis_of_partialDeriv`, `IsNearBound.of_axis_of_partialDeriv` from the two
  partial derivatives);
* `abs_sub_le_of_tendsto`: a function with bounded gradient and limit `L` at the origin from the
  open upper half-plane is within `K |x|` of `L`;
* `isNearBound_coord`: the coordinates have near bounds of order `1/2`; `IsNearBound.of_bounded`:
  bounded `C¹` functions have near bounds of order `-1/2`; `IsNearBound.mul_of_order_le`: the
  products of near bounds with a normalized order and the constant `9 A B`;
* `partialDeriv_coord_mul_eq`, `partialDeriv_coord_mul_same`, `partialDeriv_coord_mul_ne`: the
  derivatives of products with a coordinate; `mem_foot_segment`, `apply_le_norm_of_nonneg`.

All statements are for all functions with the stated hypotheses.

## Relations

The near bounds `IsNearBound`, their product rule `IsNearBound.mul` and the criterion
`IsNearBound.of_fderiv` are in `NearBounds.lean`.

`ResidualNearProfile.lean`, `ResidualNearTemperature.lean` and `ResidualNearRanges.lean` use the
criteria for the factors of the residual near the origin. `ResidualNear.lean`,
`FiniteRankLocalNear.lean`, `FiniteRankNonlocalNear.lean` and `CouplingSource.lean` use
`IsNearBound.mul_of_order_le`, `IsNearBound.congr_near` and `isNearBound_coord` to put the
products together.

## What stays open

Nothing in this module.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_mul)

open PDE (partialDeriv_coord)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology ContDiff

set_option linter.missingDocs true

/-- A nonnegative coordinate is at most the norm. -/
theorem apply_le_norm_of_nonneg {j : Fin 2} {x : ℝ^2} (hx : 0 ≤ x j) : x j ≤ ‖x‖ := by
  have := abs_apply_le_norm x j; rwa [abs_of_nonneg hx] at this

variable {p A K : ℝ} {f g : ℝ^2 → ℝ}

/-- **Near bounds depend only on the values inside `|x| ≤ 3/2`.** -/
theorem IsNearBound.congr_near (h : IsNearBound p A f)
    (hfg : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 → f x = g x) : IsNearBound p A g where
  abs_le x hx0 hx1 hx3 := by rw [← hfg x hx0 hx1 hx3]; exact h.abs_le x hx0 hx1 hx3
  abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz := by
    obtain ⟨-, hz⟩ := IsNearBound.norm_bounds_of_close hxz
    rw [← hfg x hx0 hx1 (by linarith), ← hfg z hz0 hz1 (by linarith)]
    exact h.abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz

/-- The points of the horizontal segment from the foot `(0, x₁)` to `x` have nonnegative first
coordinate, the same second coordinate and norm at most `|x|`. -/
theorem mem_foot_segment {x w : ℝ^2} (hx0 : 0 ≤ x 0)
    (hw : w ∈ segment ℝ (EuclideanSpace.single 1 (x 1)) x) :
    0 ≤ w 0 ∧ w 1 = x 1 ∧ ‖w‖ ≤ ‖x‖ := by
  have hp : (EuclideanSpace.single (1 : Fin 2) (x 1) : ℝ^2) ∈ Metric.closedBall (0 : ℝ^2) ‖x‖ := by
    rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_apply_le_norm x 1
  have hwb := (convex_closedBall (0 : ℝ^2) ‖x‖).segment_subset hp
    (mem_closedBall_zero_iff.2 le_rfl) hw
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  refine ⟨?_, ?_, mem_closedBall_zero_iff.1 hwb⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : (EuclideanSpace.single (1 : Fin 2) (x 1) : ℝ^2) 0 = 0 := by simp
    rw [this]; positivity
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : (EuclideanSpace.single (1 : Fin 2) (x 1) : ℝ^2) 1 = x 1 := by simp
    rw [this, ← add_mul, hab, one_mul]

/-- **The axis bound with a power**: a function differentiable on `{x₀ ≥ 0, x₁ > 0, |x| ≤ 3/2}`
with `‖Dg‖ ≤ K |x|^m` there, `m ≥ 0`, vanishing on the vertical axis, satisfies
`|g x| ≤ K |x|^m x₀`. -/
theorem abs_le_mul_pow_of_axis (hK : 0 ≤ K) {m : ℝ} (hm : 0 ≤ m)
    (hd : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → DifferentiableAt ℝ g w)
    (hD : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → ‖fderiv ℝ g w‖ ≤ K * ‖w‖ ^ m)
    (haxis : ∀ w : ℝ^2, w 0 = 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → g w = 0)
    {x : ℝ^2} (hx0 : 0 ≤ x 0) (hx1 : 0 < x 1) (hx : ‖x‖ ≤ 3 / 2) :
    |g x| ≤ K * ‖x‖ ^ m * x 0 := by
  have hfoot : g (EuclideanSpace.single 1 (x 1)) = 0 := by
    refine haxis _ (by simp) (by simpa using hx1) ?_
    rw [PiLp.norm_single, Real.norm_eq_abs]
    exact (abs_apply_le_norm x 1).trans hx
  have h := abs_le_mul_abs_of_foot (g := g) (x := x) (K := K * ‖x‖ ^ m)
    (fun w hw ↦ by
      obtain ⟨h0, h1, h2⟩ := mem_foot_segment hx0 hw
      exact hd w h0 (h1 ▸ hx1) (h2.trans hx)) hfoot
    (fun w hw ↦ by
      obtain ⟨h0, h1, h2⟩ := mem_foot_segment hx0 hw
      refine (hD w h0 (h1 ▸ hx1) (h2.trans hx)).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h2 hm) hK)
  rwa [abs_of_nonneg hx0] at h

/-- **Near bounds from the gradient and the axis**: a function differentiable on
`{x₀ ≥ 0, x₁ > 0, |x| ≤ 3/2}`, vanishing on the vertical axis, with `‖Dg‖ ≤ K |x|^{p - 1/2}`,
`p ≥ 1/2`, has near bounds of order `p` with the constant `2^{|p - 1/2|} K`. -/
theorem IsNearBound.of_axis (hK : 0 ≤ K) (hp : 1 / 2 ≤ p)
    (hd : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → DifferentiableAt ℝ g w)
    (hD : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → ‖fderiv ℝ g w‖ ≤ K * ‖w‖ ^ (p - 1 / 2))
    (haxis : ∀ w : ℝ^2, w 0 = 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → g w = 0) :
    IsNearBound p (2 ^ |p - 1 / 2| * K) g := by
  refine IsNearBound.of_fderiv hK hd (fun x hx0 hx1 hx ↦ ?_) hD
  have h := abs_le_mul_pow_of_axis hK (by linarith) hd hD haxis hx0 hx1 hx
  have hr := IsNearBound.norm_pos_of_pos hx1
  have hx0r : x 0 ≤ ‖x‖ := by
    have := abs_apply_le_norm x 0; rwa [abs_of_nonneg hx0] at this
  calc |g x| ≤ K * ‖x‖ ^ (p - 1 / 2) * x 0 := h
    _ ≤ K * ‖x‖ ^ (p - 1 / 2) * ‖x‖ := by gcongr
    _ = K * ‖x‖ ^ (p + 1 / 2) := by
        rw [mul_assoc, ← Real.rpow_add_one hr.ne']; ring_nf

/-- **The distance to the limit at the origin**: a function differentiable on
`{x₀ ≥ 0, x₁ > 0, |x| ≤ 3/2}` with `‖Dg‖ ≤ K` there and limit `L` at the origin from the open upper
half-plane satisfies `|g x - L| ≤ K |x|`. -/
theorem abs_sub_le_of_tendsto {L : ℝ}
    (hd : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → DifferentiableAt ℝ g w)
    (hD : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → ‖fderiv ℝ g w‖ ≤ K)
    (hL : Tendsto g (𝓝[upperHalfPlane] 0) (𝓝 L)) {x : ℝ^2} (hx0 : 0 ≤ x 0) (hx1 : 0 < x 1)
    (hx : ‖x‖ ≤ 3 / 2) : |g x - L| ≤ K * ‖x‖ := by
  -- the segments from `t x` to `x`
  have hseg : ∀ t : ℝ, 0 < t → t ≤ 1 → |g x - g (t • x)| ≤ K * ‖x‖ := by
    intro t ht0 ht1
    have hmem : ∀ w ∈ segment ℝ (t • x) x, 0 ≤ w 0 ∧ 0 < w 1 ∧ ‖w‖ ≤ 3 / 2 := by
      intro w hw
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by positivity, ?_, ?_⟩
      · rcases hb.lt_or_eq with hb | hb
        · nlinarith [mul_nonneg ha (mul_nonneg ht0.le hx1.le), mul_pos hb hx1]
        · subst hb
          have : a = 1 := by linarith
          subst this; simp only [one_mul, zero_mul, add_zero]; exact mul_pos ht0 hx1
      · calc ‖a • t • x + b • x‖ ≤ ‖a • t • x‖ + ‖b • x‖ := norm_add_le _ _
          _ = a * t * ‖x‖ + b * ‖x‖ := by
              rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_pos ht0]
              ring
          _ ≤ a * ‖x‖ + b * ‖x‖ := by
              have : a * t * ‖x‖ ≤ a * ‖x‖ := by
                have := mul_le_mul_of_nonneg_left ht1 ha
                nlinarith [norm_nonneg x]
              linarith
          _ = ‖x‖ := by rw [← add_mul, hab, one_mul]
          _ ≤ 3 / 2 := hx
    have hmv := (convex_segment (t • x) x).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ by obtain ⟨h0, h1, h2⟩ := hmem w hw; exact hd w h0 h1 h2)
      (fun w hw ↦ by obtain ⟨h0, h1, h2⟩ := hmem w hw; exact hD w h0 h1 h2)
      (left_mem_segment ℝ _ x) (right_mem_segment ℝ _ x)
    rw [Real.norm_eq_abs] at hmv
    have hK : 0 ≤ K := (norm_nonneg _).trans (hD x hx0 hx1 hx)
    have hn : ‖x - t • x‖ ≤ ‖x‖ := by
      rw [show x - t • x = (1 - t) • x by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact hmv.trans (mul_le_mul_of_nonneg_left hn hK)
  -- the limit `t → 0⁺`
  have hγ : Tendsto (fun t : ℝ ↦ t • x) (𝓝[>] 0) (𝓝[upperHalfPlane] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ ↦ t • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      change 0 < (t • x) 1
      simp only [PiLp.smul_apply, smul_eq_mul]
      positivity
  have hlim : Tendsto (fun t : ℝ ↦ |g x - g (t • x)|) (𝓝[>] 0) (𝓝 |g x - L|) :=
    (tendsto_const_nhds.sub (hL.comp hγ)).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact hseg t ht.1 ht.2.le

/-- The coordinates have near bounds of order `1/2` with the constant `1`. -/
theorem isNearBound_coord (i : Fin 2) : IsNearBound (1 / 2) 1 fun x : ℝ^2 ↦ x i := by
  have h := IsNearBound.of_fderiv (p := 1 / 2) (A := 1) (f := fun x : ℝ^2 ↦ x i) zero_le_one
    (fun x _ _ _ ↦ (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).differentiableAt)
    (fun x _ _ _ ↦ by
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, one_mul]
      exact abs_apply_le_norm x i)
    (fun x _ hx1 _ ↦ by
      rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one,
        show (fun y : ℝ^2 ↦ y i) = ⇑(EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ) from rfl,
        ContinuousLinearMap.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      exact abs_apply_le_norm v i)
  simpa using h

/-- **Bounded `C¹` functions have near bounds of order `-1/2`**: if `f` is differentiable with
`|f| ≤ B` and `‖Df‖ ≤ B` on `{x₀ ≥ 0, x₁ > 0, |x| ≤ 3/2}`, the constant is `3 B`. -/
theorem IsNearBound.of_bounded {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → DifferentiableAt ℝ f w)
    (hv : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → |f w| ≤ B)
    (hD : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → ‖fderiv ℝ f w‖ ≤ B) :
    IsNearBound (-(1 / 2)) (3 * B) f := by
  have h := IsNearBound.of_fderiv (p := -(1 / 2)) (A := 3 / 2 * B) (f := f) (by positivity) hd
    (fun w hw0 hw1 hw ↦ by
      rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one]
      linarith [hv w hw0 hw1 hw])
    (fun w hw0 hw1 hw ↦ by
      have hr := IsNearBound.norm_pos_of_pos hw1
      rw [show -(1 / 2 : ℝ) - 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
      have h1 : 1 ≤ 3 / 2 * ‖w‖⁻¹ := by
        rw [le_mul_inv_iff₀ hr]; linarith
      calc ‖fderiv ℝ f w‖ ≤ B := hD w hw0 hw1 hw
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * (3 / 2 * ‖w‖⁻¹) := mul_le_mul_of_nonneg_left h1 hB
        _ = 3 / 2 * B * ‖w‖⁻¹ := by ring)
  have e : (2 : ℝ) ^ |-(1 / 2 : ℝ) - 1 / 2| * (3 / 2 * B) = 3 * B := by
    rw [show -(1 / 2 : ℝ) - 1 / 2 = -1 by norm_num, abs_neg, abs_one, Real.rpow_one]; ring
  rwa [e] at h

/-! ### Derivatives of products with a coordinate -/

/-- `∂ₖ(yⱼ f) = [k = j] f + yⱼ ∂ₖf`. -/
theorem partialDeriv_coord_mul_eq {f : ℝ^2 → ℝ} {x : ℝ^2} (hf : DifferentiableAt ℝ f x)
    (j k : Fin 2) :
    (∂[k] fun y ↦ y j * f y) x = (if k = j then f x else 0) + x j * (∂[k] f) x := by
  have hj : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y j) x :=
    (EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ).differentiableAt
  rw [partialDeriv_mul (f := fun y : ℝ^2 ↦ y j) hj hf, partialDeriv_coord]
  split_ifs <;> ring

/-- `∂ⱼ(yⱼ f) = f + yⱼ ∂ⱼf`. -/
theorem partialDeriv_coord_mul_same {f : ℝ^2 → ℝ} {x : ℝ^2} (hf : DifferentiableAt ℝ f x)
    (j : Fin 2) : (∂[j] fun y ↦ y j * f y) x = f x + x j * (∂[j] f) x := by
  rw [partialDeriv_coord_mul_eq hf]; simp

/-- `∂ₖ(yⱼ f) = yⱼ ∂ₖf` for `k ≠ j`. -/
theorem partialDeriv_coord_mul_ne {f : ℝ^2 → ℝ} {x : ℝ^2} (hf : DifferentiableAt ℝ f x)
    {j k : Fin 2} (hkj : k ≠ j) : (∂[k] fun y ↦ y j * f y) x = x j * (∂[k] f) x := by
  rw [partialDeriv_coord_mul_eq hf]; simp [hkj]

/-- The axis bound with a power from the partial derivatives. -/
theorem abs_le_mul_of_axis_of_partialDeriv (hK : 0 ≤ K) {m : ℝ} (hm : 0 ≤ m)
    (hd : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → DifferentiableAt ℝ g w)
    (hD : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 →
      |(∂[0] g) w| + |(∂[1] g) w| ≤ K * ‖w‖ ^ m)
    (haxis : ∀ w : ℝ^2, w 0 = 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → g w = 0)
    {x : ℝ^2} (hx0 : 0 ≤ x 0) (hx1 : 0 < x 1) (hx : ‖x‖ ≤ 3 / 2) :
    |g x| ≤ K * ‖x‖ ^ m * x 0 :=
  abs_le_mul_pow_of_axis hK hm hd (fun w h0 h1 h2 ↦
    (norm_fderiv_le_abs_add_abs g w).trans
    (hD w h0 h1 h2)) haxis hx0 hx1 hx

/-- Near bounds of order `p ≥ 1/2` from the partial derivatives and the axis. -/
theorem IsNearBound.of_axis_of_partialDeriv (hK : 0 ≤ K) (hp : 1 / 2 ≤ p)
    (hd : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → DifferentiableAt ℝ g w)
    (hD : ∀ w : ℝ^2, 0 ≤ w 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 →
      |(∂[0] g) w| + |(∂[1] g) w| ≤ K * ‖w‖ ^ (p - 1 / 2))
    (haxis : ∀ w : ℝ^2, w 0 = 0 → 0 < w 1 → ‖w‖ ≤ 3 / 2 → g w = 0) :
    IsNearBound p (2 ^ |p - 1 / 2| * K) g :=
  IsNearBound.of_axis hK hp hd (fun w h0 h1 h2 ↦ (norm_fderiv_le_abs_add_abs g w).trans
    (hD w h0 h1 h2)) haxis

/-- The product of near bounds with the constant `9 A B` (for `q ≤ 5/2`) and a normalized order. -/
theorem IsNearBound.mul_of_order_le {p q r A B : ℝ} {f g : ℝ^2 → ℝ} (hf : IsNearBound p A f)
    (hg : IsNearBound q B g) (hq : -(1 / 2) ≤ q) (hq3 : q ≤ 5 / 2) (hr : p + q + 1 / 2 = r) :
    IsNearBound r (9 * A * B) fun x ↦ f x * g x := by
  have h := hf.mul hg hq
  rw [hr] at h
  refine h.mono ?_
  have h2 : (2 : ℝ) ^ (q + 1 / 2) ≤ 8 := by
    calc (2 : ℝ) ^ (q + 1 / 2) ≤ 2 ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 8 := by norm_num
  have hA := hf.nonneg
  have hB := hg.nonneg
  have : 0 ≤ A * B := mul_nonneg hA hB
  nlinarith

end Euler.BoundaryBlowup
