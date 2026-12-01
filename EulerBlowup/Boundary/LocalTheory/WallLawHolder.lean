/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityHolder
public import EulerBlowup.Boundary.LocalTheory.WallLawRegularity

/-!
# The Schauder estimate of the wall law

## Motivation

The Hölder a priori estimates of the half-plane system need a Schauder estimate of the velocity
law: the gradient of the velocity is Hölder with a constant linear in the Hölder norm of the
vorticity. Does the velocity law of the wall satisfy it on the whole closed upper half-plane?
(step 1 of the Euler outline, the local theory near the wall; question `bb-euler`)

## The idea

For a datum `f` continuous on the closed upper half-plane `H̄`, `α`-Hölder there with constant
`M` and bounded by `B`, the derivative of the cut-off velocity `η u` of a cell stream of `f` is
`α`-Hölder on `H̄` with constant `C (M + B)`. Inside the disc of radius `3/8` this is the
Schauder estimate of `Du` together with the Lipschitz bounds of `η`, `Dη`, and of `u`, whose
derivative is bounded by `C (M + B)`. Points at distance at least `1/32` use the bound of the
derivative; closer points with one of them outside the disc of radius `3/8` both lie where
`η u` vanishes.

The derivatives of the approximations of the wall law converge to the derivative of the wall
law, so the estimate passes to `wallLaw` for data supported in the disc of radius `1/16`, and
`wallLaw` satisfies the Schauder estimate `HalfPlaneSystem.IsHolderVelocityLaw` with the
constants `wallLawHolderConst`.

## Main results

* `exists_norm_fderiv_cutVelocity_sub_le_holder`: the Schauder estimate of the cut-off velocity
  on `H̄`, for **all** `α ∈ (0, 1)`, all data continuous on `H̄`, bounded by `B` and `α`-Hölder
  with constant `M`, and all cell streams of the data at the scale one.
* `exists_norm_fderivWithin_wallLaw_sub_le_holder`: the same estimate for the wall law, for
  **all** such data supported in a disc of radius `R ≤ 1/16`.
* `isHolderVelocityLaw_wall`: `wallLaw` satisfies `HalfPlaneSystem.IsHolderVelocityLaw` for data
  supported in the disc of radius `1/16`, with the constants `wallLawHolderConst` (a definition
  by choice from `exists_isHolderVelocityLaw_wall`). It is **one example** of a velocity law
  with the Schauder estimate, the one of the cylinder; the half-plane Biot-Savart law is the
  other one in these libraries.

## Relations

Inside the disc the inputs are `exists_norm_fderivWithin_rescaledVelocity_le_linear` and
`exists_norm_fderivWithin_rescaledVelocity_sub_le_holder` (`NearWallVelocityHolder.lean`) and
the size bound `exists_norm_rescaledVelocity_le` (`NearWallVelocitySize.lean`). The Lipschitz
bounds of the cutoff are `exists_abs_velocityCutoff_sub_le` and
`exists_norm_fderiv_velocityCutoff_sub_le` (`WallLawLogLipschitz.lean`). The passage to the
limit uses `contDiffOn_wallLaw` and `abs_lawSmoothing_sub_le` (`WallLawDerivative.lean`).

`WellPosedness.lean` takes `isHolderVelocityLaw_wall` as the Schauder hypothesis of the general
local theory, next to `isVelocityLaw_wall` (`WallLawRegularity.lean`).

## What stays open

The constants `wallLawHolderConst α` are not computed. The estimate for the law is for data
supported in the disc of radius `1/16`.
-/

@[expose] public noncomputable section

open Set Filter Metric PDE.Analysis
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-- **The Schauder estimate of the cut-off velocity**: for data bounded by `B` and `α`-Hölder
with constant `M` on the closed upper half-plane, the derivative of the cut-off velocity of a
cell stream is `α`-Hölder on the closed upper half-plane with constant `C (M + B)`. -/
theorem exists_norm_fderiv_cutVelocity_sub_le_holder {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {B M : ℝ}, ContinuousOn f H̄ → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) →
      IsRescaledStream 1 f φ → ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        ‖fderiv ℝ (cutVelocity φ) y - fderiv ℝ (cutVelocity φ) z‖ ≤
          C * (M + B) * ‖y - z‖ ^ α := by
  obtain ⟨CS, hCS, hS⟩ := exists_norm_fderivWithin_rescaledVelocity_le_linear hα hα1
  obtain ⟨CH, hCH, hH⟩ := exists_norm_fderivWithin_rescaledVelocity_sub_le_holder hα hα1
  obtain ⟨Cs, hCs, hs⟩ := exists_norm_rescaledVelocity_le
  obtain ⟨c₀, hc₀, hη⟩ := exists_abs_velocityCutoff_sub_le
  obtain ⟨c₁, hc₁, hDη⟩ := exists_norm_fderiv_velocityCutoff_le
  obtain ⟨c₂, hc₂, hDη'⟩ := exists_norm_fderiv_velocityCutoff_sub_le
  set K := CS + c₁ * Cs
  refine ⟨(c₀ + c₁) * CS + CH + c₂ * Cs + 64 * K, by positivity,
    fun {f φ B M} hf hM hB hfH hφ y z hy hz ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  have hφ2 := hφ.contDiff
  set L := M + B
  have hL0 : 0 ≤ L := by positivity
  have hBL : B ≤ L := by linarith
  -- Bounds of `u`, `Du` inside the disc of radius `3/8`.
  set u := rescaledVelocity 1 φ
  have hDu : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 3 / 8 → ‖fderiv ℝ u x‖ ≤ CS * L := fun x hx hx3 ↦ by
    rw [← fderivWithin_rescaledVelocity hφ2 hx (apply_one_lt_one hx3)]
    exact hS hf hM hB hfH hφ x hx hx3
  have hu : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 3 / 8 → ‖u x‖ ≤ Cs * L := fun x hx hx3 ↦
    (hs hf hB hφ x hx hx3).trans (mul_le_mul_of_nonneg_left hBL hCs)
  set S : Set (ℝ^2) := H̄ ∩ closedBall 0 (3 / 8)
  have hSc : Convex ℝ S :=
    (convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).isLinear 0).inter
      (convex_closedBall _ _)
  have hmem {x : ℝ^2} (hx : 0 ≤ x 1) (hx3 : ‖x‖ ≤ 3 / 8) : x ∈ S := ⟨hx, by simpa using hx3⟩
  have huL : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → ‖y‖ ≤ 3 / 8 → ‖z‖ ≤ 3 / 8 →
      ‖u y - u z‖ ≤ CS * L * ‖y - z‖ := fun y z hy hz hy3 hz3 ↦
    hSc.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (contDiffAt_rescaledVelocity hφ2
        (apply_one_lt_one (by simpa using hx.2))).differentiableAt (by norm_num))
      (fun x hx ↦ hDu x (And.left hx) (by simpa using hx.2)) (hmem hz hz3) (hmem hy hy3)
  -- The bound of the derivative of the cut-off velocity on `H̄`.
  have hD : ∀ x : ℝ^2, 0 ≤ x 1 → ‖fderiv ℝ (cutVelocity φ) x‖ ≤ K * L := fun x hx ↦ by
    rcases le_or_gt ‖x‖ (3 / 8) with hx3 | hx3
    · refine (norm_fderiv_cutVelocity_le hφ2 hDη hx (apply_one_lt_one hx3)).trans ?_
      rw [fderivWithin_rescaledVelocity hφ2 hx (apply_one_lt_one hx3)]
      have h1 := hDu x hx hx3
      have h2 := mul_le_mul_of_nonneg_left (hu x hx hx3) hc₁
      nlinarith
    · rw [fderiv_cutVelocity_eq_zero φ (by linarith), norm_zero]
      positivity
  set d := ‖y - z‖ ^ α
  have hd0 : 0 ≤ d := Real.rpow_nonneg (norm_nonneg _) α
  rcases le_or_gt (1 / 32) ‖y - z‖ with hfar | hnear
  · -- Far points.
    have hd := one_div_thirtyTwo_le_rpow hfar hα hα1.le
    calc ‖fderiv ℝ (cutVelocity φ) y - fderiv ℝ (cutVelocity φ) z‖
        ≤ ‖fderiv ℝ (cutVelocity φ) y‖ + ‖fderiv ℝ (cutVelocity φ) z‖ := norm_sub_le _ _
      _ ≤ 64 * K * L * d := by
          have := hD y hy
          have := hD z hz
          have : 0 ≤ K * L := by positivity
          nlinarith
      _ ≤ ((c₀ + c₁) * CS + CH + c₂ * Cs + 64 * K) * L * d := by
          have : 0 ≤ ((c₀ + c₁) * CS + CH + c₂ * Cs) * L * d := by positivity
          nlinarith
  by_cases hin : ‖y‖ ≤ 3 / 8 ∧ ‖z‖ ≤ 3 / 8
  · -- Both points inside the disc of radius `3/8`.
    obtain ⟨hy3, hz3⟩ := hin
    have hy1 := apply_one_lt_one hy3
    have hz1 := apply_one_lt_one hz3
    have hdα : ‖y - z‖ ≤ d :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (by linarith) hα1.le
    rw [fderiv_cutVelocity hφ2 hy1, fderiv_cutVelocity hφ2 hz1, add_sub_add_comm,
      smul_sub_smul_eq, smulRight_sub_smulRight_eq]
    have hHH := hH hf hM hB hfH hφ y z hy hz hy3 hz3
    rw [fderivWithin_rescaledVelocity hφ2 hy hy1, fderivWithin_rescaledVelocity hφ2 hz hz1]
      at hHH
    have e1 : ‖(velocityCutoff y - velocityCutoff z) • fderiv ℝ u y‖ ≤ c₀ * d * (CS * L) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hη y z).trans (mul_le_mul_of_nonneg_left hdα hc₀)) (hDu y hy hy3)
        (norm_nonneg _) (by positivity)
    have e2 : ‖velocityCutoff z • (fderiv ℝ u y - fderiv ℝ u z)‖ ≤ CH * L * d := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_velocityCutoff_le z)).trans hHH
    have e3 : ‖(fderiv ℝ velocityCutoff y - fderiv ℝ velocityCutoff z).smulRight (u y)‖ ≤
        c₂ * d * (Cs * L) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul ((hDη' y z).trans (mul_le_mul_of_nonneg_left hdα hc₂)) (hu y hy hy3)
        (norm_nonneg _) (by positivity)
    have e4 : ‖(fderiv ℝ velocityCutoff z).smulRight (u y - u z)‖ ≤ c₁ * (CS * L * d) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hDη z) ((huL y z hy hz hy3 hz3).trans
        (mul_le_mul_of_nonneg_left hdα (by positivity))) (norm_nonneg _) hc₁
    have hsum := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e1 e2))
      ((norm_add_le _ _).trans (add_le_add e3 e4)))
    refine hsum.trans ?_
    have hKd : 0 ≤ 64 * K * L * d := by positivity
    calc c₀ * d * (CS * L) + CH * L * d + (c₂ * d * (Cs * L) + c₁ * (CS * L * d))
        = ((c₀ + c₁) * CS + CH + c₂ * Cs) * L * d := by ring
      _ ≤ ((c₀ + c₁) * CS + CH + c₂ * Cs) * L * d + 64 * K * L * d := by linarith
      _ = ((c₀ + c₁) * CS + CH + c₂ * Cs + 64 * K) * L * d := by ring
  · -- Close points, one of them outside the disc of radius `3/8`: both derivatives vanish.
    have hyz : 5 / 16 < ‖y‖ ∧ 5 / 16 < ‖z‖ := by
      have h1 := norm_sub_norm_le y z
      have h2 := norm_sub_norm_le z y
      rw [norm_sub_rev z y] at h2
      rcases not_and_or.mp hin with h | h <;> push Not at h <;> constructor <;> linarith
    rw [fderiv_cutVelocity_eq_zero φ hyz.1, fderiv_cutVelocity_eq_zero φ hyz.2, sub_zero,
      norm_zero]
    positivity

/-- **The Schauder estimate of the wall law** for data supported in the disc of radius `1/16`,
`α`-Hölder with constant `M` and bounded by `B` on the closed upper half-plane. -/
theorem exists_norm_fderivWithin_wallLaw_sub_le_holder {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ^2 → ℝ} {R B M : ℝ}, R ≤ 1 / 16 → ContinuousOn f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → ∀ x x' : ℝ^2, 0 ≤ x 1 → 0 ≤ x' 1 →
        ‖fderivWithin ℝ (wallLaw f) H̄ x - fderivWithin ℝ (wallLaw f) H̄ x'‖ ≤
          C * (M + B) * ‖x - x'‖ ^ α := by
  obtain ⟨C, hC, h⟩ := exists_norm_fderiv_cutVelocity_sub_le_holder hα hα1
  refine ⟨C, hC, fun {f R B M} hR hf hfR hM hB x x' hx hx' ↦ ?_⟩
  have hM0 := nonneg_of_holder hM
  have hder := (contDiffOn_wallLaw hf hR hfR hα hα1 hM0 hM).2
  refine le_of_tendsto ((hder x hx).sub (hder x' hx')).norm (Eventually.of_forall fun n ↦ ?_)
  exact h (contDiff_halfPlaneSmoothing (lawScale_pos n) hf).continuous.continuousOn hM0
    (fun y _ ↦ abs_halfPlaneSmoothing_le (lawScale_pos n) hB y)
    (fun y z _ _ ↦ abs_lawSmoothing_sub_le hf hα hM n y z)
    (isRescaledStream_lawStream hf hR hfR n) x x' hx hx'

/-- **The wall law satisfies the Schauder estimate** for data supported in the disc of radius
`1/16`, for some constants. -/
theorem exists_isHolderVelocityLaw_wall :
    ∃ Ch : ℝ → ℝ, HalfPlaneSystem.IsHolderVelocityLaw wallLaw (1 / 16) Ch := by
  classical
  choose C hC h using fun (α : ℝ) (h : 0 < α ∧ α < 1) ↦
    exists_norm_fderivWithin_wallLaw_sub_le_holder h.1 h.2
  refine ⟨fun α ↦ if h : 0 < α ∧ α < 1 then C α h else 0, fun {α} hα hα1 ↦ ?_,
    fun {f R B M α} hα hα1 hR hf hfR hM hB x x' hx hx' ↦ ?_⟩
  · rw [dite_eq_left ⟨hα, hα1⟩]
    exact hC α ⟨hα, hα1⟩
  · rw [dite_eq_left ⟨hα, hα1⟩]
    exact h α ⟨hα, hα1⟩ hR hf hfR hM hB x x' hx hx'

/-- The constants of the Schauder estimate of the wall law. -/
def wallLawHolderConst : ℝ → ℝ :=
  exists_isHolderVelocityLaw_wall.choose

/-- **The wall law satisfies the Schauder estimate** for data supported in the disc of radius
`1/16`, with the constants `wallLawHolderConst`: the derivative of the law of a datum that is
bounded by `B` and `α`-Hölder with constant `M` is `α`-Hölder on the closed upper half-plane
with constant `wallLawHolderConst α * (M + B)`. The general local theory takes it as a
hypothesis. Proof: the estimate of the cut-off velocities of the smoothings, which keep the
bound and the Hölder constant of the datum, passes to the limit of the derivatives. -/
theorem isHolderVelocityLaw_wall :
    HalfPlaneSystem.IsHolderVelocityLaw wallLaw (1 / 16) wallLawHolderConst :=
  exists_isHolderVelocityLaw_wall.choose_spec

end Euler.BoundaryBlowup
