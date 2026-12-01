/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.WallLawVelocity
public import PDE.Analysis.Calculus.HolderInterpolation

/-!
# The log-Lipschitz derivative of the cut-off velocity

## Motivation

The log-Lipschitz bound of the derivative of the velocity of the cell holds inside the disc of
radius `3/8`. A velocity law has to satisfy it on the whole closed upper half-plane. Does the
cut-off velocity do so? (step 1 of the Euler outline, the local theory near the wall; question
`bb-euler`)

## The idea

For a datum `f` of class `C¹` within the closed upper half-plane `H̄`, supported in the disc of
radius `1/8`, with `|f| ≤ B₁` and gradient bounded by `B₁` there, the derivative of the cut-off
velocity `η u` of a cell stream of `f` is log-Lipschitz on `H̄`:

```text
‖D(η u)(y) - D(η u)(z)‖ ≤ C B₁ |y - z| (1 + log⁺ (1 / |y - z|)).
```

Inside the disc of radius `3/8` this is the log-Lipschitz bound of `Du` together with the
Lipschitz bounds of `η`, `Dη`, and of `u`, whose derivative is bounded by the homogeneous Kato
bound for the exponent `1/2`. Points at distance at least `1/32` use the bound of the
derivative; closer points with one of them outside the disc of radius `3/8` both lie where
`η u` vanishes.

## Main results

* `exists_norm_fderiv_cutVelocity_sub_le`: the log-Lipschitz bound on `H̄`, for **all** data
  that are `C¹` within `H̄`, vanish there outside a disc of radius `R ≤ 1/8` and have `|f| ≤ B₁`
  and `|Df| ≤ B₁`, and all cell streams of the data at the scale one.
* `exists_abs_velocityCutoff_sub_le`, `exists_norm_fderiv_velocityCutoff_sub_le`: the cutoff and its
  derivative are Lipschitz (**one example**, the cutoff `velocityCutoff`).
* `smul_sub_smul_eq`, `smulRight_sub_smulRight_eq`: the difference of two products, split in the two
  factors (**all** scalars, maps and vectors).

## Relations

Inside the disc the inputs are `exists_norm_fderivWithin_rescaledVelocity_sub_le`
(`NearWallVelocityLogLipschitz.lean`), the homogeneous Kato bound
`exists_norm_fderivWithin_rescaledVelocity_le_osgood` (`NearWallVelocityKato.lean`) and the size
bound `exists_norm_rescaledVelocity_le` (`NearWallVelocitySize.lean`). The cutoff
`velocityCutoff` and the formula `fderiv_cutVelocity` are from `WallLawVelocity.lean`.

`WallLawDerivative.lean` passes the bound to the wall law
(`exists_norm_fderivWithin_wallLaw_sub_le`). `WallLawHolder.lean` uses the two Lipschitz bounds
of the cutoff; its Schauder estimate and `exists_cutVelocity_higher` (`WallLawHigher.lean`)
follow the same three cases.

## What stays open

The constant `C` is not computed. Nothing else in this module.
-/

@[expose] public noncomputable section

open Set Filter Metric
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-- The cutoff is Lipschitz. -/
theorem exists_abs_velocityCutoff_sub_le :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y z : ℝ^2, |velocityCutoff y - velocityCutoff z| ≤ c * ‖y - z‖ := by
  obtain ⟨c, hc, h⟩ := exists_norm_fderiv_velocityCutoff_le
  refine ⟨c, hc, fun y z ↦ ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ contDiff_velocityCutoff.differentiable (by simp) x) (fun x _ ↦ h x)
    (mem_univ z) (mem_univ y)
  rwa [← Real.norm_eq_abs]

/-- The derivative of the cutoff is Lipschitz. -/
theorem exists_norm_fderiv_velocityCutoff_sub_le :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y z : ℝ^2,
      ‖fderiv ℝ velocityCutoff y - fderiv ℝ velocityCutoff z‖ ≤ c * ‖y - z‖ := by
  obtain ⟨c, hc, h⟩ := exists_norm_iteratedFDeriv_velocityCutoff_le 2
  have hd : ContDiff ℝ 1 (fderiv ℝ velocityCutoff) :=
    contDiff_velocityCutoff.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  refine ⟨c, hc, fun y z ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hd.differentiable (by norm_num) x) (fun x _ ↦ ?_) (mem_univ z) (mem_univ y)⟩
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
  exact h 2 le_rfl x

/-- `a • b - a' • b' = (a - a') • b + a' • (b - b')`. -/
theorem smul_sub_smul_eq (a a' : ℝ) (b b' : ℝ^2 →L[ℝ] ℝ^2) :
    a • b - a' • b' = (a - a') • b + a' • (b - b') := by
  module

/-- The difference of two rank-one maps, split in the two factors. -/
theorem smulRight_sub_smulRight_eq (a a' : ℝ^2 →L[ℝ] ℝ) (b b' : ℝ^2) :
    a.smulRight b - a'.smulRight b' = (a - a').smulRight b + a'.smulRight (b - b') := by
  ext v : 1
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply,
    Pi.add_apply, ContinuousLinearMap.smulRight_apply, sub_smul, smul_sub]
  abel

/-- **The log-Lipschitz derivative of the cut-off velocity** for `C¹` data supported in the disc
of radius `1/8`: if `|f| ≤ B₁` and `|Df| ≤ B₁` on `H̄`, then
`‖D(η u)(y) - D(η u)(z)‖ ≤ C B₁ |y - z| (1 + log⁺ (1 / |y - z|))` for all `y`, `z` in `H̄`.

It is the form of the log-Lipschitz bound that a velocity law needs, on all of `H̄`. Proof: for
two points inside the disc of radius `3/8`, the product rule with the log-Lipschitz bound of
`Du` and the Lipschitz bounds of `η`, `Dη` and `u`; two points at distance at least `1/32` use
the bound of the derivative; in the remaining case both derivatives vanish. -/
theorem exists_norm_fderiv_cutVelocity_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {R B₁ : ℝ}, R ≤ 1 / 8 → ContDiffOn ℝ 1 f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) → (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B₁) →
      (∀ y : ℝ^2, 0 ≤ y 1 → ‖fderivWithin ℝ f H̄ y‖ ≤ B₁) → IsRescaledStream 1 f φ →
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        ‖fderiv ℝ (cutVelocity φ) y - fderiv ℝ (cutVelocity φ) z‖ ≤
          C * B₁ * ‖y - z‖ * (1 + Real.posLog (1 / ‖y - z‖)) := by
  obtain ⟨CL, hCL, hL⟩ := exists_norm_fderivWithin_rescaledVelocity_sub_le
  obtain ⟨Cs, hCs, hs⟩ := exists_norm_rescaledVelocity_le
  obtain ⟨CO, hCO, hO⟩ :=
    exists_norm_fderivWithin_rescaledVelocity_le_osgood (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨c₀, hc₀, hη⟩ := exists_abs_velocityCutoff_sub_le
  obtain ⟨c₁, hc₁, hDη⟩ := exists_norm_fderiv_velocityCutoff_le
  obtain ⟨c₂, hc₂, hDη'⟩ := exists_norm_fderiv_velocityCutoff_sub_le
  set K₁ := 6 * CO
  set K := K₁ + c₁ * Cs
  refine ⟨(c₀ + c₁) * K₁ + CL + c₂ * Cs + 64 * K, by positivity,
    fun {f φ R B₁} hR hf hfR hB hB₁ hφ y z hy hz ↦ ?_⟩
  have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0 (by simp))
  have hφ2 := hφ.contDiff
  -- `f` is Lipschitz and `1/2`-Hölder on `H̄`.
  have hfL : ∀ y ∈ H̄, ∀ z ∈ H̄, ‖f y - f z‖ ≤ B₁ * ‖y - z‖ := fun y hy z hz ↦
    PDE.Analysis.convex_closedUpperHalfPlane.norm_image_sub_le_of_norm_fderivWithin_le
      (hf.differentiableOn (by norm_num)) hB₁ hz hy
  have hfH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |f y - f z| ≤ (B₁ + 2 * B₁) * ‖y - z‖ ^ (1 / 2 : ℝ) := fun y z hy hz ↦ by
    have h := PDE.Analysis.norm_sub_le_max_mul_rpow (S := H̄) (f := f)
      (fun y hy z hz ↦ by rw [dist_eq_norm]; exact hfL y hy z hz)
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hB y hy)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hy hz
    rw [Real.norm_eq_abs, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (max_le_add_of_nonneg hB0 (by positivity))
      (by positivity))
  have hfc : ContinuousOn f H̄ := hf.continuousOn
  -- Bounds of `u`, `Du` inside the disc of radius `3/8`.
  set u := rescaledVelocity 1 φ
  have hDu : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 3 / 8 → ‖fderiv ℝ u x‖ ≤ K₁ * B₁ := fun x hx hx3 ↦ by
    rw [← fderivWithin_rescaledVelocity hφ2 hx (apply_one_lt_one hx3)]
    refine (hO hfc hfH (by positivity) hB le_rfl hφ x hx hx3).trans ?_
    have := PDE.Analysis.osgoodModulus_le_of_le hB0
      (show B₁ ≤ 2 * B₁ + (B₁ + 2 * B₁) by linarith)
    nlinarith
  have hu : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 3 / 8 → ‖u x‖ ≤ Cs * B₁ := fun x hx hx3 ↦
    hs hfc hB hφ x hx hx3
  set S : Set (ℝ^2) := H̄ ∩ closedBall 0 (3 / 8)
  have hSc : Convex ℝ S := PDE.Analysis.convex_closedUpperHalfPlane.inter (convex_closedBall _ _)
  have hmem {x : ℝ^2} (hx : 0 ≤ x 1) (hx3 : ‖x‖ ≤ 3 / 8) : x ∈ S := ⟨hx, by simpa using hx3⟩
  have huL : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → ‖y‖ ≤ 3 / 8 → ‖z‖ ≤ 3 / 8 →
      ‖u y - u z‖ ≤ K₁ * B₁ * ‖y - z‖ := fun y z hy hz hy3 hz3 ↦
    hSc.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (contDiffAt_rescaledVelocity hφ2
        (apply_one_lt_one (by simpa using hx.2))).differentiableAt (by norm_num))
      (fun x hx ↦ hDu x (And.left hx) (by simpa using hx.2)) (hmem hz hz3) (hmem hy hy3)
  -- The bound of the derivative of the cut-off velocity on `H̄`.
  have hD : ∀ x : ℝ^2, 0 ≤ x 1 → ‖fderiv ℝ (cutVelocity φ) x‖ ≤ K * B₁ := fun x hx ↦ by
    rcases le_or_gt ‖x‖ (3 / 8) with hx3 | hx3
    · refine (norm_fderiv_cutVelocity_le hφ2 hDη hx (apply_one_lt_one hx3)).trans ?_
      rw [fderivWithin_rescaledVelocity hφ2 hx (apply_one_lt_one hx3)]
      have h1 := hDu x hx hx3
      have h2 := mul_le_mul_of_nonneg_left (hu x hx hx3) hc₁
      nlinarith
    · rw [fderiv_cutVelocity_eq_zero φ (by linarith), norm_zero]
      positivity
  have hlog : 1 ≤ 1 + Real.posLog (1 / ‖y - z‖) := le_add_of_nonneg_right (Real.posLog_nonneg)
  have hd0 : 0 ≤ ‖y - z‖ := norm_nonneg _
  rcases le_or_gt (1 / 32) ‖y - z‖ with hfar | hnear
  · -- Far points.
    calc ‖fderiv ℝ (cutVelocity φ) y - fderiv ℝ (cutVelocity φ) z‖
        ≤ ‖fderiv ℝ (cutVelocity φ) y‖ + ‖fderiv ℝ (cutVelocity φ) z‖ := norm_sub_le _ _
      _ ≤ 64 * K * B₁ * ‖y - z‖ := by
          have := hD y hy
          have := hD z hz
          have : 0 ≤ K * B₁ := by positivity
          nlinarith
      _ ≤ ((c₀ + c₁) * K₁ + CL + c₂ * Cs + 64 * K) * B₁ * ‖y - z‖ := by
          have : 0 ≤ ((c₀ + c₁) * K₁ + CL + c₂ * Cs) * B₁ * ‖y - z‖ := by positivity
          nlinarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hlog
  by_cases hin : ‖y‖ ≤ 3 / 8 ∧ ‖z‖ ≤ 3 / 8
  · -- Both points inside the disc of radius `3/8`.
    obtain ⟨hy3, hz3⟩ := hin
    have hy1 := apply_one_lt_one hy3
    have hz1 := apply_one_lt_one hz3
    rw [fderiv_cutVelocity hφ2 hy1, fderiv_cutVelocity hφ2 hz1, add_sub_add_comm,
      smul_sub_smul_eq, smulRight_sub_smulRight_eq]
    have hLL := hL hR hf hfR hB₁ hφ y z hy hz hy3 hz3
    rw [fderivWithin_rescaledVelocity hφ2 hy hy1, fderivWithin_rescaledVelocity hφ2 hz hz1]
      at hLL
    have e1 : ‖(velocityCutoff y - velocityCutoff z) • fderiv ℝ u y‖ ≤
        c₀ * ‖y - z‖ * (K₁ * B₁) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hη y z) (hDu y hy hy3) (norm_nonneg _) (by positivity)
    have e2 : ‖velocityCutoff z • (fderiv ℝ u y - fderiv ℝ u z)‖ ≤
        CL * B₁ * ‖y - z‖ * (1 + Real.posLog (1 / ‖y - z‖)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_velocityCutoff_le z)).trans hLL
    have e3 : ‖(fderiv ℝ velocityCutoff y - fderiv ℝ velocityCutoff z).smulRight (u y)‖ ≤
        c₂ * ‖y - z‖ * (Cs * B₁) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hDη' y z) (hu y hy hy3) (norm_nonneg _) (by positivity)
    have e4 : ‖(fderiv ℝ velocityCutoff z).smulRight (u y - u z)‖ ≤
        c₁ * (K₁ * B₁ * ‖y - z‖) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hDη z) (huL y z hy hz hy3 hz3) (norm_nonneg _) hc₁
    have hsum := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e1 e2))
      ((norm_add_le _ _).trans (add_le_add e3 e4)))
    refine hsum.trans ?_
    set L := 1 + Real.posLog (1 / ‖y - z‖)
    set P := B₁ * ‖y - z‖
    have hP : 0 ≤ P := by positivity
    have hX : 0 ≤ ((c₀ + c₁) * K₁ + c₂ * Cs) * P := by positivity
    have hXL := le_mul_of_one_le_right hX hlog
    have hKL : 0 ≤ 64 * K * P * L := by positivity
    calc c₀ * ‖y - z‖ * (K₁ * B₁) + CL * B₁ * ‖y - z‖ * L +
          (c₂ * ‖y - z‖ * (Cs * B₁) + c₁ * (K₁ * B₁ * ‖y - z‖))
        = ((c₀ + c₁) * K₁ + c₂ * Cs) * P + CL * P * L := by ring
      _ ≤ ((c₀ + c₁) * K₁ + c₂ * Cs) * P * L + CL * P * L + 64 * K * P * L := by linarith
      _ = ((c₀ + c₁) * K₁ + CL + c₂ * Cs + 64 * K) * B₁ * ‖y - z‖ * L := by ring
  · -- Close points, one of them outside the disc of radius `3/8`: both derivatives vanish.
    have hyz : 5 / 16 < ‖y‖ ∧ 5 / 16 < ‖z‖ := by
      have h1 := norm_sub_norm_le y z
      have h2 := norm_sub_norm_le z y
      rw [norm_sub_rev z y] at h2
      rcases not_and_or.mp hin with h | h <;> push Not at h <;> constructor <;> linarith
    rw [fderiv_cutVelocity_eq_zero φ hyz.1, fderiv_cutVelocity_eq_zero φ hyz.2, sub_zero,
      norm_zero]
    positivity

end Euler.BoundaryBlowup
