/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ResidualNearTools
public import PDE.FDeriv.Laplacian.Product
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The nonlinear ranges and the wall factor near the origin

## Motivation

The jets of the residual difference are removed with the ranges `F̄_{χ,k}` of the nonlinear
modes, which are monomials times a cutoff, and the cylinder contributes the factor `r⁻⁴ - 1`.
After the leading monomial and the linear term `4 C_l x₁` are subtracted, to which order do the
ranges and the factor vanish at the origin? (step 4 of the Euler outline, the comparison of
Part I, Section 6.4.5; question `bb-euler`)

## The idea

The first range is the Laplacian of `(x₀x₁³/6) χ`, and the other two are the monomials `x₀x₁`
and `x₀²/2` times `χ`, for the cutoff `χ = χ_NF` (Part I (4.11), (4.18)). For the first, the
product rule for the Laplacian gives the monomial `x₀x₁` times `χ`, terms with `∇χ` and a term
with `Δχ`. Since `χ(0) = 1` and `χ` is smooth, `χ - 1` has near bounds of order `1/2` and the
other factors are smooth, so each range minus its monomial has order `5/2`. The wall factor is
a function of `x₁` alone, and its value and derivative are bounded by `(c x₁)²` and
`c (c x₁)`.

## Main results

* `nonlinearRange_zero_sub_eq`: `F̄_{χ,1} - x₀x₁ = x₀x₁ (χ - 1) + 2 ((x₁³/6) ∂ₓχ + (x₀x₁²/2) ∂ᵧχ) +
  (x₀x₁³/6) Δχ` for the cutoff `χ = χ_NF` of the nonlinear modes, with `χ(0) = 1`;
* `exists_isNearBound_nonlinearRange_sub`: the three ranges minus their monomials `x₀x₁`, `x₀x₁`,
  `x₀²/2` have near bounds of order `5/2`;
* `isNearBound_wallFactor`: the second-order wall factor `r⁻⁴ - 1 - 4c x₁`, `r = 1 - c x₁`, has
  near bounds of order `3/2` with the constant `1280 c²`, for `0 < c ≤ 1/3` (all such scales).
* `exists_isNearBound_nonlinearCutoff_sub_one`: `χ_NF - 1` has near bounds of order `1/2`;
  `exists_isNearBound_of_contDiff`, `exists_near_bound_of_contDiff`: a smooth function has near
  bounds of order `-1/2`; `nonlinearCutoff_zero_eq_one`: `χ_NF(0) = 1`.

## Relations

The ranges `nonlinearRange` and the cutoff `nonlinearCutoff` are defined in
`BoussinesqBlowup/Boundary/Interfaces/FiniteRank.lean`. The near bounds and their algebra are
in `NearBounds.lean`, the tools for functions of one coordinate in `ResidualNearTools.lean`.

`ResidualNear.lean`, `FiniteRankLocalNear.lean` and `FiniteRankNonlocalNear.lean` use
`exists_isNearBound_nonlinearRange_sub`; `ResidualNear.lean` and `FiniteRankLocalNear.lean` use
`isNearBound_wallFactor`.

## What stays open

Nothing in this module. The constant `1280` is not sharp.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (4.11), (4.18), Section 6.4.5.
-/

@[expose] public noncomputable section

open PDE (laplacian_mul partialDeriv_comp_coord partialDeriv_const partialDeriv_coord
  partialDeriv_mul)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### The ranges of the nonlinear modes near the origin -/

section Ranges

open PDE (laplacian)

/-- The cutoff of the nonlinear modes is `1` at the origin. -/
theorem nonlinearCutoff_zero_eq_one : nonlinearCutoff 0 = 1 := by
  simp [nonlinearCutoff, nearCutoff, Real.smoothTransition.zero]

/-- **Bounds of a smooth function near the origin**: a `C^∞` function and its gradient are
bounded on the closed disc of radius `3/2`. -/
theorem exists_near_bound_of_contDiff {g : ℝ^2 → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ B, 0 ≤ B ∧ ∀ x : ℝ^2, ‖x‖ ≤ 3 / 2 → |g x| ≤ B ∧ ‖fderiv ℝ g x‖ ≤ B := by
  have hK : IsCompact (Metric.closedBall (0 : ℝ^2) (3 / 2)) := isCompact_closedBall 0 _
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn
    (hg.continuous_fderiv (by simp)).continuousOn
  refine ⟨max (max B₁ B₂) 0, le_max_right _ _, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have := hB₁ x (mem_closedBall_zero_iff.2 hx)
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have := hB₂ x (mem_closedBall_zero_iff.2 hx)
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- A smooth function has near bounds of order `-1/2`. -/
theorem exists_isNearBound_of_contDiff {g : ℝ^2 → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ B, 0 ≤ B ∧ IsNearBound (-(1 / 2)) B g := by
  obtain ⟨B, hB, h⟩ := exists_near_bound_of_contDiff hg
  exact ⟨3 * B, by positivity, IsNearBound.of_bounded hB
    (fun x _ _ _ ↦ (hg.differentiable (by simp)) x) (fun x _ _ hx ↦ (h x hx).1)
    (fun x _ _ hx ↦ (h x hx).2)⟩

/-- **`χ_NF - 1` has near bounds of order `1/2`**: it vanishes at the origin and is smooth. -/
theorem exists_isNearBound_nonlinearCutoff_sub_one :
    ∃ B, 0 ≤ B ∧ IsNearBound (1 / 2) B (fun x ↦ nonlinearCutoff x - 1) := by
  have hχ := contDiff_nonlinearCutoff
  obtain ⟨B, hB, h⟩ := exists_near_bound_of_contDiff hχ
  have hd : ∀ x : ℝ^2, DifferentiableAt ℝ (fun x ↦ nonlinearCutoff x - 1) x := fun x ↦
    ((hχ.differentiable (by simp)) x).sub (differentiableAt_const _)
  have hD : ∀ x : ℝ^2, fderiv ℝ (fun x ↦ nonlinearCutoff x - 1) x = fderiv ℝ nonlinearCutoff x :=
    fun _ ↦ fderiv_sub_const 1
  have hv : ∀ x : ℝ^2, ‖x‖ ≤ 3 / 2 → |nonlinearCutoff x - 1| ≤ B * ‖x‖ := by
    intro x hx
    have hseg : ∀ w ∈ segment ℝ (0 : ℝ^2) x, ‖w‖ ≤ 3 / 2 := fun w hw ↦ by
      have := (convex_closedBall (0 : ℝ^2) ‖x‖).segment_subset
        (mem_closedBall_zero_iff.2 (by simp)) (mem_closedBall_zero_iff.2 le_rfl) hw
      exact (mem_closedBall_zero_iff.1 this).trans hx
    have hmv := (convex_segment (0 : ℝ^2) x).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hχ.differentiable (by simp)) w) (fun w hw ↦ (h w (hseg w hw)).2)
      (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
    rwa [nonlinearCutoff_zero_eq_one, Real.norm_eq_abs, sub_zero] at hmv
  refine ⟨2 ^ |(1 / 2 : ℝ) - 1 / 2| * B, by positivity, IsNearBound.of_fderiv hB
    (fun x _ _ _ ↦ hd x) (fun x _ _ hx ↦ ?_) (fun x _ _ hx ↦ ?_)⟩
  · rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]; exact hv x hx
  · rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one, hD]; exact (h x hx).2

/-- The localized quartic `x₀x₁³/6` as a product. -/
private theorem quartic_eq : (fun y : ℝ^2 ↦ y 0 * y 1 ^ 3 / 6 * nonlinearCutoff y) =
    fun y ↦ (1 / 6 * (y 0 * (y 1 * y 1 * y 1))) * nonlinearCutoff y := by
  funext y; ring

private theorem laplacian_quartic' (x : ℝ^2) :
    laplacian (fun y : ℝ^2 ↦ 1 / 6 * (y 0 * (y 1 * y 1 * y 1))) x = x 0 * x 1 := by
  have c0 := differentiableAt_apply_coord 0
  have c1 := differentiableAt_apply_coord 1
  have e0 : ∂[0] (fun y : ℝ^2 ↦ 1 / 6 * (y 0 * (y 1 * y 1 * y 1))) =
      fun y ↦ 1 / 6 * (y 1 * y 1 * y 1) := by
    funext y
    have := c0 y; have := c1 y
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
  have e1 : ∂[1] (fun y : ℝ^2 ↦ 1 / 6 * (y 0 * (y 1 * y 1 * y 1))) =
      fun y ↦ 1 / 2 * (y 0 * (y 1 * y 1)) := by
    funext y
    have := c0 y; have := c1 y
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
    ring
  have := c0 x; have := c1 x
  simp only [laplacian, Fin.sum_univ_two]
  rw [show (fun y ↦ (∂[0] fun y : ℝ^2 ↦ 1 / 6 * (y 0 * (y 1 * y 1 * y 1))) y) =
      ∂[0] (fun y : ℝ^2 ↦ 1 / 6 * (y 0 * (y 1 * y 1 * y 1))) from rfl,
    show (fun y ↦ (∂[1] fun y : ℝ^2 ↦ 1 / 6 * (y 0 * (y 1 * y 1 * y 1))) y) =
      ∂[1] (fun y : ℝ^2 ↦ 1 / 6 * (y 0 * (y 1 * y 1 * y 1))) from rfl, e0, e1]
  simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
  simp
  ring

/-- **The first nonlinear range near the origin**:
`F̄_{χ,1} - x₀x₁ = x₀x₁ (χ - 1) + 2 ((x₁³/6) ∂ₓχ + (x₀x₁²/2) ∂ᵧχ) + (x₀x₁³/6) Δχ`. -/
theorem nonlinearRange_zero_sub_eq (x : ℝ^2) :
    (nonlinearRange 0).component 0 x - x 0 * x 1 =
      x 0 * x 1 * (nonlinearCutoff x - 1) + 2 * (1 / 6 * (x 1 * x 1 * x 1) *
        (∂[0] nonlinearCutoff) x + 1 / 2 * (x 0 * (x 1 * x 1)) * (∂[1] nonlinearCutoff) x) +
        1 / 6 * (x 0 * (x 1 * x 1 * x 1)) * laplacian nonlinearCutoff x := by
  have hq : ContDiff ℝ ∞ (fun y : ℝ^2 ↦ 1 / 6 * (y 0 * (y 1 * y 1 * y 1))) :=
    contDiff_const.mul ((contDiff_apply_coord 0).mul
      (((contDiff_apply_coord 1).mul (contDiff_apply_coord 1)).mul (contDiff_apply_coord 1)))
  have c0 := differentiableAt_apply_coord 0
  have c1 := differentiableAt_apply_coord 1
  have e0 : (∂[0] fun y : ℝ^2 ↦ 1 / 6 * (y 0 * (y 1 * y 1 * y 1))) x =
      1 / 6 * (x 1 * x 1 * x 1) := by
    have := c0 x; have := c1 x
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
  have e1 : (∂[1] fun y : ℝ^2 ↦ 1 / 6 * (y 0 * (y 1 * y 1 * y 1))) x =
      1 / 2 * (x 0 * (x 1 * x 1)) := by
    have := c0 x; have := c1 x
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
    ring
  change laplacian (fun y : ℝ^2 ↦ y 0 * y 1 ^ 3 / 6 * nonlinearCutoff y) x - x 0 * x 1 = _
  rw [quartic_eq, laplacian_mul (hq.contDiffAt.of_le (by simp))
    ((contDiff_nonlinearCutoff.of_le (by simp)).contDiffAt), laplacian_quartic',
    Fin.sum_univ_two, e0, e1]
  ring

end Ranges

/-! ### The near bounds of the ranges and of the wall factor -/

section RangeBounds

open PDE (laplacian)

private theorem coord_mul_coord :
    IsNearBound (3 / 2) 3 (fun x : ℝ^2 ↦ x 0 * x 1) ∧
      IsNearBound (3 / 2) 3 (fun x : ℝ^2 ↦ x 0 * x 0) ∧
      IsNearBound (3 / 2) 3 (fun x : ℝ^2 ↦ x 1 * x 1) := by
  have c0 := isNearBound_coord 0
  have c1 := isNearBound_coord 1
  have h : ((1 : ℝ) + 2 ^ ((1 / 2 : ℝ) + 1 / 2)) * 1 * 1 = 3 := by norm_num
  have e : (1 / 2 : ℝ) + 1 / 2 + 1 / 2 = 3 / 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · have := c0.mul c1 (by norm_num); rwa [h, e] at this
  · have := c0.mul c0 (by norm_num); rwa [h, e] at this
  · have := c1.mul c1 (by norm_num); rwa [h, e] at this

/-- **The ranges of the nonlinear modes minus their monomials** have near bounds of order `5/2`. -/
theorem exists_isNearBound_nonlinearRange_sub : ∃ C, 0 ≤ C ∧
    IsNearBound (5 / 2) C (fun x ↦ (nonlinearRange 0).component 0 x - x 0 * x 1) ∧
    IsNearBound (5 / 2) C (fun x ↦ (nonlinearRange 1).component 1 x - x 0 * x 1) ∧
    IsNearBound (5 / 2) C (fun x ↦ (nonlinearRange 2).component 2 x - x 0 * x 0 / 2) := by
  obtain ⟨B, hB, hχ⟩ := exists_isNearBound_nonlinearCutoff_sub_one
  have hs := contDiff_nonlinearCutoff
  obtain ⟨B₀, hB₀, h₀⟩ := exists_isNearBound_of_contDiff (hs.partialDeriv 0)
  obtain ⟨B₁, hB₁, h₁⟩ := exists_isNearBound_of_contDiff (hs.partialDeriv 1)
  have hΔ : ContDiff ℝ ∞ (laplacian nonlinearCutoff) := by
    have e : laplacian nonlinearCutoff =
        fun x ↦ (∂[0] (∂[0] nonlinearCutoff)) x + (∂[1] (∂[1] nonlinearCutoff)) x := by
      funext x; simp only [laplacian, Fin.sum_univ_two]
    rw [e]
    exact ((hs.partialDeriv 0).partialDeriv 0).add ((hs.partialDeriv 1).partialDeriv 1)
  obtain ⟨B₂, hB₂, h₂⟩ := exists_isNearBound_of_contDiff hΔ
  obtain ⟨h01, h00, h11⟩ := coord_mul_coord
  have c0 := isNearBound_coord 0
  have c1 := isNearBound_coord 1
  -- `x₀ x₁ (χ - 1)`
  have t1 := h01.mul hχ (by norm_num)
  rw [show (3 / 2 : ℝ) + 1 / 2 + 1 / 2 = 5 / 2 by norm_num] at t1
  -- `x₁³ ∂ₓχ` and `x₀ x₁² ∂ᵧχ`
  have t2 := (h11.mul c1 (by norm_num)).mul h₀ (by norm_num)
  rw [show (3 / 2 : ℝ) + 1 / 2 + 1 / 2 + -(1 / 2) + 1 / 2 = 5 / 2 by norm_num] at t2
  have t3 := (c0.mul h11 (by norm_num)).mul h₁ (by norm_num)
  rw [show (1 / 2 : ℝ) + 3 / 2 + 1 / 2 + -(1 / 2) + 1 / 2 = 5 / 2 by norm_num] at t3
  -- `x₀ x₁³ Δχ`
  have t4 := ((c0.mul (h11.mul c1 (by norm_num)) (by norm_num)).mul h₂ (by norm_num)).of_le_order
    (p := 5 / 2) (by norm_num)
  -- the sums
  have s0 := ((t1.add ((t2.const_mul (1 / 3)).add (t3.const_mul 1))).add (t4.const_mul (1 / 6)))
  have s1 := t1
  have s2 := (h00.mul hχ (by norm_num)).const_mul (1 / 2)
  rw [show (3 / 2 : ℝ) + 1 / 2 + 1 / 2 = 5 / 2 by norm_num] at s2
  obtain ⟨A0, hA0⟩ : ∃ A, IsNearBound (5 / 2) A
      (fun x ↦ (nonlinearRange 0).component 0 x - x 0 * x 1) :=
    ⟨_, s0.congr fun x _ _ ↦ by beta_reduce; rw [nonlinearRange_zero_sub_eq x]; ring⟩
  obtain ⟨A1, hA1⟩ : ∃ A, IsNearBound (5 / 2) A
      (fun x ↦ (nonlinearRange 1).component 1 x - x 0 * x 1) :=
    ⟨_, s1.congr fun x _ _ ↦ by
      beta_reduce
      rw [show (nonlinearRange 1).component 1 x = x 0 * x 1 * nonlinearCutoff x from rfl]
      ring⟩
  obtain ⟨A2, hA2⟩ : ∃ A, IsNearBound (5 / 2) A
      (fun x ↦ (nonlinearRange 2).component 2 x - x 0 * x 0 / 2) :=
    ⟨_, s2.congr fun x _ _ ↦ by
      beta_reduce
      rw [show (nonlinearRange 2).component 2 x = x 0 ^ 2 / 2 * nonlinearCutoff x from rfl]
      ring⟩
  have k0 := hA0.nonneg
  have k1 := hA1.nonneg
  have k2 := hA2.nonneg
  exact ⟨A0 + A1 + A2, by positivity, hA0.mono (by linarith), hA1.mono (by linarith),
    hA2.mono (by linarith)⟩

end RangeBounds

/-! ### The wall factor -/

section Wall

/-- The bounds of `r⁻⁴ - 1 - 4s` and of its derivative `4c (r⁻⁵ - 1)`, `r = 1 - s`, `s = c t`,
for `0 ≤ s ≤ 1/2`. -/
private theorem wall_bounds {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (hs : c * t ≤ 1 / 2) :
    |1 / (1 - c * t) ^ 4 - 1 - 4 * c * t| ≤ 160 * (c * t) ^ 2 ∧
      |4 * c / (1 - c * t) ^ 5 - 4 * c| ≤ 640 * c * (c * t) := by
  set s := c * t with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hr : 1 / 2 ≤ 1 - s := by linarith
  have hr0 : 0 < 1 - s := by linarith
  have h4 : 1 / 16 ≤ (1 - s) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hr 4; norm_num at this ⊢; linarith
  have h5 : 1 / 32 ≤ (1 - s) ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hr 5; norm_num at this ⊢; linarith
  constructor
  · have e : 1 / (1 - s) ^ 4 - 1 - 4 * c * t =
        s ^ 2 * (10 - 20 * s + 15 * s ^ 2 - 4 * s ^ 3) / (1 - s) ^ 4 := by
      rw [show 4 * c * t = 4 * s by rw [hsdef]; ring]
      field_simp
      ring
    have hs2 : s ≤ 1 / 2 := hs
    have hP0 : 0 ≤ 10 - 20 * s + 15 * s ^ 2 - 4 * s ^ 3 := by
      have : 0 ≤ s ^ 2 * (15 - 4 * s) := mul_nonneg (sq_nonneg s) (by linarith)
      nlinarith
    have hP1 : 10 - 20 * s + 15 * s ^ 2 - 4 * s ^ 3 ≤ 10 := by
      have : 0 ≤ s * (20 - 15 * s) := mul_nonneg hs0 (by linarith)
      have : 0 ≤ s ^ 3 := by positivity
      nlinarith
    rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc s ^ 2 * (10 - 20 * s + 15 * s ^ 2 - 4 * s ^ 3) ≤ s ^ 2 * 10 := by gcongr
      _ = 160 * s ^ 2 * (1 / 16) := by ring
      _ ≤ 160 * s ^ 2 * (1 - s) ^ 4 := by gcongr
  · have e : 4 * c / (1 - s) ^ 5 - 4 * c =
        4 * c * s * (5 - 10 * s + 10 * s ^ 2 - 5 * s ^ 3 + s ^ 4) / (1 - s) ^ 5 := by
      field_simp
      ring
    have hs2 : s ≤ 1 / 2 := hs
    have hQ0 : 0 ≤ 5 - 10 * s + 10 * s ^ 2 - 5 * s ^ 3 + s ^ 4 := by
      have : 0 ≤ s ^ 2 * (10 - 5 * s) := mul_nonneg (sq_nonneg s) (by linarith)
      have : 0 ≤ s ^ 4 := by positivity
      nlinarith
    have hQ1 : 5 - 10 * s + 10 * s ^ 2 - 5 * s ^ 3 + s ^ 4 ≤ 5 := by
      have : 0 ≤ s * (10 - 10 * s) := mul_nonneg hs0 (by linarith)
      have : 0 ≤ s ^ 3 * (5 - s) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc 4 * c * s * (5 - 10 * s + 10 * s ^ 2 - 5 * s ^ 3 + s ^ 4) ≤ 4 * c * s * 5 := by
          gcongr
      _ = 640 * c * s * (1 / 32) := by ring
      _ ≤ 640 * c * s * (1 - s) ^ 5 := by gcongr

/-- The derivative of `t ↦ 1/(1 - c t)⁴ - 1 - 4ct`. -/
private theorem hasDerivAt_wall {c t : ℝ} (ht : 1 - c * t ≠ 0) :
    HasDerivAt (fun t ↦ 1 / (1 - c * t) ^ 4 - 1 - 4 * c * t)
      (4 * c / (1 - c * t) ^ 5 - 4 * c) t := by
  have h1 : HasDerivAt (fun t ↦ 1 - c * t) (-c) t := by
    have := ((hasDerivAt_id t).const_mul c).const_sub 1
    simpa using this
  have h2 := (h1.pow 4).inv (pow_ne_zero 4 ht)
  have h3 := ((h2.sub_const 1).sub ((hasDerivAt_id t).const_mul (4 * c)))
  convert h3 using 1
  · funext s; simp [one_div]
  · simp only [Pi.pow_apply]
    field_simp
    ring

/-- **The second-order wall factor** `r⁻⁴ - 1 - 4c x₁`, `r = 1 - c x₁`, has near bounds of order
`3/2` with the constant `1280 c²`, for `0 < c ≤ 1/3`. It is the part of the factor `r⁻⁴ - 1` of
the cylinder that remains after the jet `4 c θ̄_xx(0)` is removed. Proof: the factor is a
function of `x₁` with value at most `160 (c x₁)²` and derivative at most `640 c (c x₁)`, and
`IsNearBound.of_fderiv` applies. -/
theorem isNearBound_wallFactor {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 3) :
    IsNearBound (3 / 2) (1280 * c ^ 2)
      (fun y ↦ 1 / radius c y ^ 4 - 1 - 4 * c * y 1) := by
  set G : ℝ → ℝ := fun t ↦ 1 / (1 - c * t) ^ 4 - 1 - 4 * c * t with hG
  have hW : (fun y : ℝ^2 ↦ 1 / radius c y ^ 4 - 1 - 4 * c * y 1) = fun y ↦ G (y 1) := by
    funext y; simp only [hG, radius]
  have hst : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ 3 / 2 → c * y 1 ≤ 1 / 2 := by
    intro y h1 h2
    have := abs_apply_le_norm y 1
    rw [abs_of_pos h1] at this
    nlinarith
  have hG' : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ 3 / 2 →
      HasDerivAt G (4 * c / (1 - c * y 1) ^ 5 - 4 * c) (y 1) := fun y h1 h2 ↦
    hasDerivAt_wall (by linarith [hst y h1 h2])
  have hy1 : ∀ y : ℝ^2, y 1 ≤ ‖y‖ := fun y ↦ (le_abs_self _).trans (abs_apply_le_norm y 1)
  rw [hW]
  -- near bounds from the value bound `640 c² |y|²` and the gradient bound `640 c² |y|`
  have h := IsNearBound.of_fderiv (p := 3 / 2) (A := 640 * c ^ 2) (f := fun y : ℝ^2 ↦ G (y 1))
    (by positivity) (fun y _ h1 h2 ↦ (hG' y h1 h2).differentiableAt.comp
      (f := fun y : ℝ^2 ↦ y 1) y (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt)
    (fun y _ h1 h2 ↦ ?_) (fun y _ h1 h2 ↦ ?_)
  · have e : (2 : ℝ) ^ |(3 / 2 : ℝ) - 1 / 2| * (640 * c ^ 2) = 1280 * c ^ 2 := by
      rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, abs_one, Real.rpow_one]; ring
    rwa [e] at h
  -- the value: `|G(x₁)| ≤ 160 (c x₁)²`
  · obtain ⟨hb, -⟩ := wall_bounds hc.le h1.le (hst y h1 h2)
    rw [show (3 / 2 : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : (c * y 1) ^ 2 ≤ c ^ 2 * ‖y‖ ^ 2 := by
      rw [mul_pow]; gcongr; exact hy1 y
    calc |G (y 1)| ≤ 160 * (c * y 1) ^ 2 := hb
      _ ≤ 160 * (c ^ 2 * ‖y‖ ^ 2) := by gcongr
      _ ≤ 640 * c ^ 2 * ‖y‖ ^ 2 := by nlinarith [sq_nonneg (c * ‖y‖)]
  -- the gradient: only the derivative in `x₁` is not zero, and it is at most `640 c (c x₁)`
  · obtain ⟨-, hb⟩ := wall_bounds hc.le h1.le (hst y h1 h2)
    have hd := (hG' y h1 h2).differentiableAt
    have p0 : (∂[0] fun y : ℝ^2 ↦ G (y 1)) y = 0 := by
      rw [partialDeriv_comp_coord 0 1 hd]; simp
    have p1 : (∂[1] fun y : ℝ^2 ↦ G (y 1)) y = 4 * c / (1 - c * y 1) ^ 5 - 4 * c := by
      rw [partialDeriv_comp_coord 1 1 hd, (hG' y h1 h2).deriv]; simp
    have hs := norm_fderiv_le_abs_add_abs (fun y : ℝ^2 ↦ G (y 1)) y
    rw [p0, p1, abs_zero, zero_add] at hs
    rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one]
    calc _ ≤ |4 * c / (1 - c * y 1) ^ 5 - 4 * c| := hs
      _ ≤ 640 * c * (c * y 1) := hb
      _ ≤ 640 * c ^ 2 * ‖y‖ := by
          have := mul_le_mul_of_nonneg_left (hy1 y) (by positivity : (0 : ℝ) ≤ 640 * c ^ 2)
          nlinarith

end Wall

end Euler.BoundaryBlowup
