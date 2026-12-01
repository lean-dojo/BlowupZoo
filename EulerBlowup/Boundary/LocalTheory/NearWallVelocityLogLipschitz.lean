/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityKato
import PDE.Fluid.Incompressible.StreamVelocityNorm
import PDE.Analysis.Calculus.HolderInterpolation

/-!
# The log-Lipschitz bound of the velocity derivative near the wall

## Motivation

For a vorticity with a bounded gradient, how regular is the derivative of the velocity of the
cell up to the wall? The answer of the half-plane Biot-Savart law is a log-Lipschitz modulus,
and the local theory asks the same of every velocity law (step 1 of the Euler outline, the local
theory near the wall; question `bb-euler`).

## The idea

For data `f` that are `C¹` within the closed upper half-plane with `|Df| ≤ B₁` there and vanish
there outside the disc of radius `1/8` (so that `|f| ≤ B₁/2`), the derivative of the velocity of
the cell stream is log-Lipschitz on the closed upper half-plane inside the disc of radius `3/8`:

```text
|Du(y) - Du(z)| ≤ C B₁ |y - z| (1 + log⁺ (1 / |y - z|)).
```

In the representation `D∇^⊥ψ = D u[χ Ω†] - D∇^⊥G[Z] - D u[p]` of the weighted stream
`ψ = φ r^{1/2}`, the two Biot-Savart terms are log-Lipschitz by the half-plane law for the `C¹`
data `χ Ω†` and `p`, whose derivatives are at most `C B₁`, and `D∇^⊥G[Z]` is Lipschitz by the
interior estimates of order three. The remaining terms of `Du` are products of Lipschitz weights
with `D∇^⊥ψ`, `∇^⊥ψ`, `Dψ` and `ψ`, which are bounded by `C B₁` and, except `D∇^⊥ψ`, Lipschitz
with constant `C B₁`.

## Main results

* `exists_norm_fderivWithin_rescaledVelocity_sub_le`: the log-Lipschitz bound of `Du` on the
  closed upper half-plane inside the disc of radius `3/8`, for **all** data that are `C¹` within
  the closed upper half-plane, vanish there outside a disc of radius `R ≤ 1/8` and have
  `|Df| ≤ B₁`, and all cell streams of the data at the scale one.
* `exists_norm_fderiv_planarStreamVelocity_weightedStream_le_of_contDiffOn`: `|D∇^⊥ψ| ≤ C B₁`
  inside the disc of radius `ρ < a`, for **all** pairs of nested cutoffs and `C¹` data with
  `|f| ≤ B₁` and `|Df| ≤ B₁`.
* `exists_norm_fderiv_planarStreamVelocity_weightedStream_sub_le`: the log-Lipschitz bound of
  `D∇^⊥ψ`, the same scope.
* `exists_fderivWithin_cutoffVorticity`: the localized vorticity of `C¹` data is `C¹` with
  derivative at most `c (B₁ + B)` (**all** cutoffs).
* `norm_fderiv_planarStreamVelocity_greenPotential_wallCommutator_sub_le`: `D∇^⊥G[Z]` is
  Lipschitz inside the disc of radius `ρ < a` with the constant
  `2 (2³ (c_b + 1/4) B / ((a - ρ)/6)³)` (**all** cutoffs).

## Relations

The representation is `fderiv_planarStreamVelocity_weightedStream_eq` and the bound of
`D∇^⊥ψ` comes from `exists_norm_fderiv_planarStreamVelocity_weightedStream_le_osgood` at the
exponent `1/2` (`NearWallVelocityKato.lean`). The derivative bound of `p` is
`exists_norm_fderiv_wallPotential_le`, the Lipschitz weights are
`exists_lipschitz_wallVelocityWeight` and `exists_lipschitz_wallStreamWeight`, and the formula
for `Du` is `fderiv_rescaledVelocity_eq` (`NearWallVelocityWeights.lean`). The log-Lipschitz
bound of the Biot-Savart terms is a field of `HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity`.

`WallLawLogLipschitz.lean` transfers the theorem to the cut-off velocity.
`NearWallVelocityHigherStream.lean` starts its bootstrap from
`exists_norm_fderiv_planarStreamVelocity_weightedStream_le_of_contDiffOn`. The theorem
`exists_norm_fderiv_planarStreamVelocity_greenPotential_wallCommutator_sub_le` of
`NearWallVelocityHolder.lean` states the Lipschitz bound of `D∇^⊥G[Z]` with an unnamed constant.

## What stays open

The constants `C` are not computed. The bound is inside the disc of radius `3/8`.
-/

@[expose] public noncomputable section

open Set Filter Metric GreenFunction SobolevSpace IncompressibleFlow
open scoped Topology
open PDE.Analysis (evenReflection evenReflection_of_nonneg continuous_evenReflection)

open PDE.Analysis (convex_closedUpperHalfPlane)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

variable {χ χ' f φ : ℝ^2 → ℝ} {a b a' b' B : ℝ}

private theorem le_mul_one_add_posLog {t : ℝ} (ht : 0 ≤ t) :
    t ≤ t * (1 + Real.posLog (1 / t)) := by
  nlinarith [Real.posLog_nonneg (x := 1 / t)]

private theorem norm_smul_sub_smul_le_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (X Y : E) : ‖a • X - b • Y‖ ≤ |a| * ‖X - Y‖ + |a - b| * ‖Y‖ := by
  have : a • X - b • Y = a • (X - Y) + (a - b) • Y := by
    rw [smul_sub, sub_smul]; abel
  rw [this]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

private theorem norm_smulRight_sub_smulRight_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c₁ c₂ : ℝ^2 →L[ℝ] ℝ) (v₁ v₂ : E) :
    ‖c₁.smulRight v₁ - c₂.smulRight v₂‖ ≤ ‖c₁ - c₂‖ * ‖v₁‖ + ‖c₂‖ * ‖v₁ - v₂‖ := by
  have : c₁.smulRight v₁ - c₂.smulRight v₂ =
      (c₁ - c₂).smulRight v₁ + c₂.smulRight (v₁ - v₂) := by
    ext1 h
    simp [sub_smul, smul_sub]
  rw [this]
  refine (norm_add_le _ _).trans_eq ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]

/-! ### Data of class `C¹` -/

private theorem abs_sub_le_of_fderivWithin {f : ℝ^2 → ℝ} {B₁ : ℝ} (hf : ContDiffOn ℝ 1 f H̄)
    (hB₁ : ∀ y : ℝ^2, 0 ≤ y 1 → ‖fderivWithin ℝ f H̄ y‖ ≤ B₁) {y z : ℝ^2} (hy : 0 ≤ y 1)
    (hz : 0 ≤ z 1) : |f y - f z| ≤ B₁ * ‖y - z‖ := by
  have := convex_closedUpperHalfPlane.norm_image_sub_le_of_norm_fderivWithin_le
    (hf.differentiableOn one_ne_zero) (fun x hx ↦ hB₁ x hx) hz hy
  rwa [Real.norm_eq_abs] at this

private theorem abs_le_of_fderivWithin {f : ℝ^2 → ℝ} {R B₁ : ℝ} (hR : R ≤ 1 / 8)
    (hf : ContDiffOn ℝ 1 f H̄) (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0)
    (hB₁ : ∀ y : ℝ^2, 0 ≤ y 1 → ‖fderivWithin ℝ f H̄ y‖ ≤ B₁) {y : ℝ^2} (hy : 0 ≤ y 1) :
    |f y| ≤ B₁ / 2 := by
  have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ y hy)
  by_cases hyR : R < ‖y‖
  · rw [hfR y hy hyR, abs_zero]
    positivity
  set e : ℝ^2 := EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)
  have he : ‖e‖ = 1 / 2 := by simp [e]
  have hz : 0 ≤ (y + e) 1 := by simpa [e] using hy
  have hzR : R < ‖y + e‖ := by
    have := norm_sub_norm_le e (-y)
    rw [norm_neg, sub_neg_eq_add, add_comm] at this
    linarith [not_lt.mp hyR]
  have h := abs_sub_le_of_fderivWithin hf hB₁ hy hz
  rw [hfR _ hz hzR, sub_zero, show y - (y + e) = -e by abel, norm_neg, he] at h
  linarith

/-- **The localized vorticity of `C¹` data**: for `f` `C¹` within the closed upper half-plane
with `|f| ≤ B` and `|Df| ≤ B₁` there, `χ Ω†` is `C¹` within it with derivative at most
`c (B₁ + B)`. -/
theorem exists_fderivWithin_cutoffVorticity (hχ : IsWallCutoff χ a b) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {f : ℝ^2 → ℝ} {B B₁ : ℝ}, ContDiffOn ℝ 1 f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) →
      (∀ y : ℝ^2, 0 ≤ y 1 → ‖fderivWithin ℝ f H̄ y‖ ≤ B₁) →
      ContDiffOn ℝ 1 (fun y ↦ χ y * weightedVorticity 1 f y) H̄ ∧
        ∀ y : ℝ^2, 0 ≤ y 1 →
          ‖fderivWithin ℝ (fun y ↦ χ y * weightedVorticity 1 f y) H̄ y‖ ≤ c * (B₁ + B) := by
  obtain ⟨C, hC, hCw⟩ := exists_bound_wallVorticityWeight hχ
  have hw := contDiff_wallVorticityWeight hχ
  refine ⟨C, hC, fun {f B B₁} hf hB hB₁ ↦ ?_⟩
  have hfun : (fun y ↦ χ y * weightedVorticity 1 f y) =
      fun y ↦ wallVorticityWeight χ y * f y := funext (cutoffVorticity_eq_mul χ f)
  rw [hfun]
  refine ⟨(hw.of_le (by simp)).contDiffOn.mul hf, fun y hy ↦ ?_⟩
  have huds := uniqueDiffOn_closedUpper y hy
  have hwd : DifferentiableAt ℝ (wallVorticityWeight χ) y := hw.differentiable (by simp) y
  rw [fderivWithin_fun_mul huds hwd.differentiableWithinAt
    (hf.differentiableOn one_ne_zero y hy), hwd.fderivWithin huds]
  obtain ⟨hw0, hw1⟩ := hCw y
  calc _ ≤ ‖wallVorticityWeight χ y • fderivWithin ℝ f H̄ y‖ +
        ‖f y • fderiv ℝ (wallVorticityWeight χ) y‖ := norm_add_le _ _
    _ ≤ C * B₁ + B * C := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul hw0 (hB₁ y hy) (norm_nonneg _) hC)
        (mul_le_mul (hB y hy) hw1 (norm_nonneg _) ((abs_nonneg _).trans (hB y hy)))
    _ = C * (B₁ + B) := by ring

/-! ### The commutator potential -/

/-- **The derivative of the velocity of the commutator potential is Lipschitz** inside the
disc of radius `ρ < a`, with constant `2 (2³ (c_b + 1/4) B / ((a - ρ)/6)³)`. -/
theorem norm_fderiv_planarStreamVelocity_greenPotential_wallCommutator_sub_le
    (hχ : IsWallCutoff χ a b) (hφ : IsRescaledStream 1 f φ) (hf : Continuous f)
    (hB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) {ρ : ℝ} (hρ : ρ < a) {y z : ℝ^2} (hyρ : ‖y‖ ≤ ρ)
    (hzρ : ‖z‖ ≤ ρ) :
    ‖fderiv ℝ (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) y -
        fderiv ℝ (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) z‖ ≤
      2 * (2 ^ 3 * ((wallSourceConst b + 1 / 4) * B) / ((a - ρ) / 6) ^ 3) * ‖y - z‖ := by
  set P := planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))
  have haρ : 0 < a - ρ := by linarith
  have hr : 0 < (a - ρ) / 6 := by linarith
  have hS : Convex ℝ (closedBall (0 : ℝ^2) ρ) := convex_closedBall _ _
  have hlt : ∀ w ∈ closedBall (0 : ℝ^2) ρ, ‖w‖ < a := fun w hw ↦ by
    rw [mem_closedBall, dist_zero_right] at hw
    linarith
  have hd : ∀ w ∈ closedBall (0 : ℝ^2) ρ, DifferentiableAt ℝ (fderiv ℝ P) w := fun w hw ↦
    ((contDiffAt_planarStreamVelocity_greenPotential_wallCommutator hχ hφ.contDiff (hlt w hw)
      2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hbound : ∀ w ∈ closedBall (0 : ℝ^2) ρ, ‖fderiv ℝ (fderiv ℝ P) w‖ ≤
      2 * (2 ^ 3 * ((wallSourceConst b + 1 / 4) * B) / ((a - ρ) / 6) ^ 3) := by
    intro w hw
    have hball : closedBall w (((3 : ℕ) : ℝ) * ((a - ρ) / 6)) ⊆ ball 0 a := by
      intro v hv
      rw [mem_closedBall] at hv
      rw [mem_ball_zero_iff]
      rw [mem_closedBall, dist_zero_right] at hw
      have := norm_le_norm_add_norm_sub' v w
      rw [← dist_eq_norm] at this
      push_cast at hv
      linarith
    have hZ := norm_iteratedFDeriv_greenPotential_wallCommutator_le hχ hφ hf hB 3 hr hball
    have hG : ContDiffAt ℝ (((2 : ℕ) : WithTop ℕ∞) + 1)
        (halfSpaceGreenPotential (wallCommutator χ φ)) w :=
      ((contDiffOn_greenPotential_wallCommutator hχ hφ.contDiff).contDiffAt
        (isOpen_ball.mem_nhds (by simpa using hlt w hw))).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have h := norm_iteratedFDeriv_planarStreamVelocity_le hG
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h.trans (by gcongr)
  have := hS.norm_image_sub_le_of_norm_fderiv_le hd hbound (by simpa using hzρ)
    (by simpa using hyρ)
  exact this

/-! ### The velocity of the localized stream -/

/-- **The derivative of the velocity of the localized stream is bounded** for `C¹` data:
`|D∇^⊥ψ| ≤ C B₁` inside the disc of radius `ρ < a`, for continuous data that are `C¹` within
the closed upper half-plane with `|f| ≤ B₁` and `|Df| ≤ B₁` there. It is the order one of the
bootstrap of the higher regularity. Proof: such a datum is Hölder of exponent `1/2` with
constant `3 B₁`, and the homogeneous Kato bound at the level `η = A = B₁` gives a multiple of
`B₁`. -/
theorem exists_norm_fderiv_planarStreamVelocity_weightedStream_le_of_contDiffOn
    (hχ : IsWallCutoff χ a b) (hχ' : IsWallCutoff χ' a' b') (hba : b < a') {ρ : ℝ}
    (hρ : ρ < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {B₁ : ℝ}, Continuous f → ContDiffOn ℝ 1 f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B₁) →
      (∀ y : ℝ^2, 0 ≤ y 1 → ‖fderivWithin ℝ f H̄ y‖ ≤ B₁) → IsRescaledStream 1 f φ →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ ρ →
        ‖fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) x‖ ≤ C * B₁ := by
  obtain ⟨C, hC, h⟩ := exists_norm_fderiv_planarStreamVelocity_weightedStream_le_osgood hχ hχ'
    hba hρ (α := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨6 * C, by positivity, ?_⟩
  intro f φ B₁ hf hf1 hfB hfD hφ x hx hxρ
  have hB0 : 0 ≤ B₁ := (abs_nonneg _).trans (hfB x hx)
  have hH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ (3 * B₁) * ‖y - z‖ ^ (1 / 2 : ℝ) := by
    intro y z hy hz
    have := PDE.Analysis.norm_sub_le_max_mul_rpow (S := H̄) (f := f) (L := B₁) (M := B₁)
      (fun y hy z hz ↦ by
        rw [Real.norm_eq_abs, dist_eq_norm]; exact abs_sub_le_of_fderivWithin hf1 hfD hy hz)
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hfB y hy)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hy hz
    rw [Real.norm_eq_abs, dist_eq_norm] at this
    have := this.trans (mul_le_mul_of_nonneg_right (max_le_add_of_nonneg hB0 (by positivity))
      (by positivity))
    linarith
  have h1 := h hf (by positivity) hfB le_rfl hH hφ x hx hxρ
  have h2 : PDE.Analysis.osgoodModulus (2 * B₁ + 3 * B₁) B₁ ≤ 2 * B₁ + 3 * B₁ :=
    PDE.Analysis.osgoodModulus_le_of_le hB0 (by linarith)
  calc _ ≤ _ := h1
    _ ≤ C * (2 * B₁ + 3 * B₁ + B₁) := by gcongr
    _ = 6 * C * B₁ := by ring

/-- **The log-Lipschitz bound of the derivative of the velocity of the localized stream**
inside the disc of radius `ρ < a`, for continuous data that are `C¹` within the closed upper
half-plane with `|f| ≤ B₁` and `|Df| ≤ B₁` there. -/
theorem exists_norm_fderiv_planarStreamVelocity_weightedStream_sub_le
    (hχ : IsWallCutoff χ a b) (hχ' : IsWallCutoff χ' a' b') (hba : b < a') {ρ : ℝ}
    (hρ : ρ < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {B₁ : ℝ}, Continuous f → ContDiffOn ℝ 1 f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B₁) →
      (∀ y : ℝ^2, 0 ≤ y 1 → ‖fderivWithin ℝ f H̄ y‖ ≤ B₁) → IsRescaledStream 1 f φ →
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
        ‖fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) y -
          fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) z‖ ≤
            C * B₁ * ‖y - z‖ * (1 + Real.posLog (1 / ‖y - z‖)) := by
  -- Derivative bounds of the localized vorticity and of the potential source.
  obtain ⟨cv, hcv, hv⟩ := exists_fderivWithin_cutoffVorticity hχ
  obtain ⟨L, hL0, hLp⟩ := exists_norm_fderiv_wallPotential_le hχ hχ' hba
  obtain ⟨cp, hcp, hpH⟩ := exists_abs_wallPotential_sub_le_rpow hχ hχ' hba (α := 1 / 2)
    (by norm_num) (by norm_num)
  have hlaw := HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity 1
  set C0 := HalfPlaneSystem.biotSavartConst 1 0 0
  have hC0 : 0 ≤ C0 := hlaw.const_nonneg 0 0
  set K₃ := 2 * (2 ^ 3 * (wallSourceConst b + 1 / 4) / ((a - ρ) / 6) ^ 3) with hK₃def
  have hK₃ : 0 ≤ K₃ := by
    have := wallSourceConst_nonneg b
    have : 0 < a - ρ := by linarith
    positivity
  refine ⟨C0 * (cv * 2) + K₃ + C0 * L, by positivity, ?_⟩
  intro f φ B₁ hf hf1 hfB hfD hφ y z hy hz hyρ hzρ
  have hB0 : 0 ≤ B₁ := (abs_nonneg _).trans (hfB y hy)
  have hb1 : b ≤ 1 := hχ.lt_one.le
  obtain ⟨hgC, hgD⟩ := hv hf1 hfB hfD
  set g := fun y ↦ χ y * weightedVorticity 1 f y
  have hgR : ∀ y : ℝ^2, 0 ≤ y 1 → b < ‖y‖ → g y = 0 :=
    fun _ _ hy ↦ cutoffVorticity_eq_zero hχ f hy.le
  -- The sources are bounded and Lipschitz, hence Hölder of exponent `1/2`, so that their
  -- Biot-Savart velocities are `C¹` up to the wall.
  have hgH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |g y - g z| ≤ (cv * (B₁ + B₁) + 2 * B₁) * ‖y - z‖ ^ (1 / 2 : ℝ) := by
    intro y z hy hz
    have hlip : ∀ y ∈ H̄, ∀ z ∈ H̄, ‖g y - g z‖ ≤ cv * (B₁ + B₁) * ‖y - z‖ :=
      fun y hy z hz ↦ convex_closedUpperHalfPlane.norm_image_sub_le_of_norm_fderivWithin_le
        (hgC.differentiableOn one_ne_zero) (fun x hx ↦ hgD x hx) hz hy
    have := PDE.Analysis.norm_sub_le_max_mul_rpow (S := H̄) (f := g) (M := B₁)
      (fun y hy z hz ↦ by rw [dist_eq_norm]; exact hlip y hy z hz)
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact abs_cutoffVorticity_le hχ hfB hy)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hy hz
    rw [Real.norm_eq_abs, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (max_le_add_of_nonneg (by positivity)
      (by positivity)) (by positivity))
  have hpC : ContDiffOn ℝ 1 (wallPotential χ φ) H̄ :=
    ((contDiff_wallPotential hχ hφ.contDiff).of_le (by norm_num)).contDiffOn
  have hpR : ∀ y : ℝ^2, 0 ≤ y 1 → b < ‖y‖ → wallPotential χ φ y = 0 :=
    fun _ _ hy ↦ wallPotential_eq_zero hχ φ hy.le
  have hpD : ∀ y : ℝ^2, 0 ≤ y 1 → ‖fderivWithin ℝ (wallPotential χ φ) H̄ y‖ ≤ L * B₁ := by
    intro y hy
    rw [((contDiff_wallPotential hχ hφ.contDiff).differentiable (by norm_num) y).fderivWithin
      (uniqueDiffOn_closedUpper y hy)]
    exact hLp hf hfB hφ y hy
  have hpH' := hpH hf hfB hφ
  have hgv := hlaw.contDiffOn_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hb1
    hgC.continuousOn hgR hgH
  have hpv := hlaw.contDiffOn_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hb1
    hpC.continuousOn hpR hpH'
  rw [fderiv_planarStreamVelocity_weightedStream_eq hχ hφ hf hy (hyρ.trans_lt hρ)
      (hgv.differentiableOn one_ne_zero y hy) (hpv.differentiableOn one_ne_zero y hy),
    fderiv_planarStreamVelocity_weightedStream_eq hχ hφ hf hz (hzρ.trans_lt hρ)
      (hgv.differentiableOn one_ne_zero z hz) (hpv.differentiableOn one_ne_zero z hz)]
  -- The two Biot-Savart terms are log-Lipschitz by the half-plane law; the commutator term is
  -- Lipschitz.
  have hlg := hlaw.norm_fderivWithin_sub_le_log hb1 hgC hgR hgD y z hy hz
  have hlp := hlaw.norm_fderivWithin_sub_le_log hb1 hpC hpR hpD y z hy hz
  have hZ := norm_fderiv_planarStreamVelocity_greenPotential_wallCommutator_sub_le hχ hφ hf hfB
    hρ hyρ hzρ
  set t := ‖y - z‖
  set ℓ := t * (1 + Real.posLog (1 / t)) with hℓ
  have htℓ : t ≤ ℓ := le_mul_one_add_posLog (norm_nonneg _)
  have hZ' : ‖fderiv ℝ (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) y -
      fderiv ℝ (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) z‖ ≤
        K₃ * B₁ * ℓ := by
    refine hZ.trans ?_
    calc _ = K₃ * B₁ * t := by rw [hK₃def]; ring
      _ ≤ K₃ * B₁ * ℓ := mul_le_mul_of_nonneg_left htℓ (mul_nonneg hK₃ hB0)
  set Gy := fderivWithin ℝ (halfPlaneVelocity g) H̄ y
  set Gz := fderivWithin ℝ (halfPlaneVelocity g) H̄ z
  set Py := fderivWithin ℝ (halfPlaneVelocity (wallPotential χ φ)) H̄ y
  set Pz := fderivWithin ℝ (halfPlaneVelocity (wallPotential χ φ)) H̄ z
  set Zy := fderiv ℝ (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) y
  set Zz := fderiv ℝ (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) z
  have heq : Gy - Zy - Py - (Gz - Zz - Pz) = (Gy - Gz) - (Zy - Zz) - (Py - Pz) := by abel
  rw [heq]
  calc _ ≤ ‖Gy - Gz‖ + ‖Zy - Zz‖ + ‖Py - Pz‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ C0 * (cv * (B₁ + B₁)) * t * (1 + Real.posLog (1 / t)) + K₃ * B₁ * ℓ +
        C0 * (L * B₁) * t * (1 + Real.posLog (1 / t)) := add_le_add (add_le_add hlg hZ') hlp
    _ = (C0 * (cv * 2) + K₃ + C0 * L) * B₁ * t * (1 + Real.posLog (1 / t)) := by
      rw [hℓ]; ring

/-! ### The velocity -/

/-- **The log-Lipschitz bound of the velocity derivative near the wall.** For data `f` that
are `C¹` within the closed upper half-plane, vanish there outside a disc of radius `R ≤ 1/8`,
and have `|Df| ≤ B₁` there, the derivative of the velocity of the cell stream satisfies
`|Du(y) - Du(z)| ≤ C B₁ |y - z| (1 + log⁺ (1 / |y - z|))` on the closed upper half-plane inside
the disc of radius `3/8`, the derivatives taken within the closed upper half-plane.

It matters because the local theory asks this modulus of the derivative of a velocity law for
`C¹` data. Proof: `Du` is a sum of products of Lipschitz weights with `D∇^⊥ψ`, `∇^⊥ψ`, `Dψ` and
`ψ`; `D∇^⊥ψ` is log-Lipschitz by the representation of the localized stream, and the other
factors are bounded and Lipschitz with constants `C B₁`. -/
theorem exists_norm_fderivWithin_rescaledVelocity_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {R B₁ : ℝ}, R ≤ 1 / 8 → ContDiffOn ℝ 1 f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) →
      (∀ y : ℝ^2, 0 ≤ y 1 → ‖fderivWithin ℝ f H̄ y‖ ≤ B₁) → IsRescaledStream 1 f φ →
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → ‖y‖ ≤ 3 / 8 → ‖z‖ ≤ 3 / 8 →
        ‖fderivWithin ℝ (rescaledVelocity 1 φ) H̄ y -
          fderivWithin ℝ (rescaledVelocity 1 φ) H̄ z‖ ≤
            C * B₁ * ‖y - z‖ * (1 + Real.posLog (1 / ‖y - z‖)) := by
  obtain ⟨χ₁, hχ₁⟩ := exists_isWallCutoff (a := 11 / 16) (b := 3 / 4) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨χ₀, hχ₀⟩ := exists_isWallCutoff (a := 13 / 16) (b := 7 / 8) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨CL, hCL, hLL⟩ := exists_norm_fderiv_planarStreamVelocity_weightedStream_sub_le hχ₁ hχ₀
    (by norm_num) (by norm_num : (3 / 8 : ℝ) < 11 / 16)
  obtain ⟨CD, hCD, hDP⟩ := exists_norm_fderiv_planarStreamVelocity_weightedStream_le_of_contDiffOn
    hχ₁ hχ₀ (by norm_num) (by norm_num : (3 / 8 : ℝ) < 11 / 16)
  obtain ⟨Cw, hCw, hw⟩ := exists_lipschitz_wallVelocityWeight
  obtain ⟨Cs, hCs, hs⟩ := exists_lipschitz_wallStreamWeight
  set K := wallSourceConst (3 / 4) + 4 * (wallSourceConst (3 / 4) + 1 / 4) / (11 / 16 - 3 / 8)
  have hK : 0 ≤ K := by norm_num [K, wallSourceConst]
  refine ⟨Cw * (CL + CD) + (Cw * K + Cw * CD) + (Cs * CD + Cs * K + Cs / 4 + K * Cs),
    by positivity, ?_⟩
  intro f φ R B₁ hR hf hfR hfD hφ y z hy hz hyρ hzρ
  have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hfD y hy)
  set F := evenReflection f
  have hFe : ∀ x : ℝ^2, 0 ≤ x 1 → F x = f x := fun _ hx ↦ evenReflection_of_nonneg hx
  have hF : Continuous F := continuous_evenReflection hf.continuousOn
  have hF1 : ContDiffOn ℝ 1 F H̄ := hf.congr fun x hx ↦ hFe x hx
  have hFD : ∀ x : ℝ^2, 0 ≤ x 1 → ‖fderivWithin ℝ F H̄ x‖ ≤ B₁ := fun x hx ↦ by
    rw [fderivWithin_congr (s := H̄) (f := f) (fun w hw ↦ hFe w hw) (hFe x hx)]
    exact hfD x hx
  have hFB : ∀ x : ℝ^2, 0 ≤ x 1 → |F x| ≤ B₁ := fun x hx ↦ by
    rw [hFe x hx]
    exact (abs_le_of_fderivWithin hR hf hfR hfD hx).trans (by linarith)
  have hφF := hφ.evenReflection
  set ψ := weightedStream 1 φ
  set P := planarStreamVelocity ψ
  -- the set of the estimate
  set S := H̄ ∩ closedBall (0 : ℝ^2) (3 / 8)
  have hSc : Convex ℝ S := convex_closedUpperHalfPlane.inter (convex_closedBall _ _)
  have hmem : ∀ {x : ℝ^2}, 0 ≤ x 1 → ‖x‖ ≤ 3 / 8 → x ∈ S := fun hx hxρ ↦
    ⟨hx, by simpa using hxρ⟩
  have hball : ∀ x ∈ S, ‖x‖ < 1 / 1 := fun x hx ↦ by
    have := hx.2
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have hPd : ∀ x ∈ S, DifferentiableAt ℝ P x := fun x hx ↦
    (contDiffAt_planarStreamVelocity (n := 1)
      ((contDiffAt_weightedStream one_pos hφ.contDiff (hball x hx)).of_le
        (by norm_num))).differentiableAt one_ne_zero
  have hψd : ∀ x ∈ S, DifferentiableAt ℝ ψ x := fun x hx ↦
    (contDiffAt_weightedStream one_pos hφ.contDiff (hball x hx)).differentiableAt (by norm_num)
  have hDPb : ∀ x ∈ S, ‖fderiv ℝ P x‖ ≤ CD * B₁ := fun x hx ↦
    hDP hF hF1 hFB hFD hφF x hx.1 (by simpa using hx.2)
  have hPb : ∀ x ∈ S, ‖P x‖ ≤ K * B₁ := fun x hx ↦
    norm_planarStreamVelocity_weightedStream_le hχ₁ hφF hF hFB
      (by norm_num : (3 / 8 : ℝ) < 11 / 16) hx.1 (by simpa using hx.2)
  have hψb : ∀ x ∈ S, |ψ x| ≤ B₁ / 4 := fun x hx ↦
    abs_weightedStream_le hφF hFB hx.1 (by have := hx.2; simp at this; linarith)
  have hys := hmem hy hyρ
  have hzs := hmem hz hzρ
  set t := ‖y - z‖
  set ℓ := t * (1 + Real.posLog (1 / t)) with hℓ
  have ht0 : 0 ≤ t := norm_nonneg _
  have htℓ : t ≤ ℓ := le_mul_one_add_posLog ht0
  have hPL : ‖P y - P z‖ ≤ CD * B₁ * t := hSc.norm_image_sub_le_of_norm_fderiv_le hPd hDPb hzs hys
  have hψL : |ψ y - ψ z| ≤ K * B₁ * t := by
    have := hSc.norm_image_sub_le_of_norm_fderiv_le hψd
      (fun x hx ↦ (norm_planarStreamVelocity_eq ψ x).symm.trans_le (hPb x hx)) hzs hys
    rwa [Real.norm_eq_abs] at this
  have hDψ : ∀ x, ‖fderiv ℝ ψ x‖ = ‖P x‖ := fun x ↦ (norm_planarStreamVelocity_eq ψ x).symm
  have hDψL : ‖fderiv ℝ ψ y - fderiv ℝ ψ z‖ ≤ CD * B₁ * t := by
    rw [fderiv_eq_streamRotation ψ y, fderiv_eq_streamRotation ψ z, ← map_sub]
    exact (norm_streamRotation_le _).trans hPL
  have hAL : ‖fderiv ℝ P y - fderiv ℝ P z‖ ≤ CL * B₁ * ℓ :=
    (hLL hF hF1 hFB hFD hφF y z hy hz hyρ hzρ).trans_eq (by rw [hℓ]; ring)
  have hx1 : ∀ {x : ℝ^2}, x ∈ S → x 1 < 1 := fun {x} hx ↦ by
    have := hball _ hx
    have := (le_abs_self (x 1)).trans (by simpa using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖)
    linarith
  rw [((contDiffAt_rescaledVelocity hφ.contDiff (hx1 hys)).differentiableAt
      one_ne_zero).fderivWithin (uniqueDiffOn_closedUpper y hy),
    ((contDiffAt_rescaledVelocity hφ.contDiff (hx1 hzs)).differentiableAt
      one_ne_zero).fderivWithin (uniqueDiffOn_closedUpper z hz),
    fderiv_rescaledVelocity_eq hφ.contDiff (hball y hys),
    fderiv_rescaledVelocity_eq hφ.contDiff (hball z hzs)]
  obtain ⟨hw0, hw1, hw2, hw3⟩ := hw y z hyρ hzρ
  obtain ⟨-, hw1z, -, -⟩ := hw z y hzρ hyρ
  obtain ⟨hs0, hs1, hs2, hs3⟩ := hs y z hyρ hzρ
  obtain ⟨-, hs1z, -, -⟩ := hs z y hzρ hyρ
  set e : ℝ^2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hT1 : ‖wallVelocityWeight y • fderiv ℝ P y - wallVelocityWeight z • fderiv ℝ P z‖ ≤
      Cw * (CL * B₁ * ℓ) + Cw * t * (CD * B₁) :=
    (norm_smul_sub_smul_le_add _ _ _ _).trans (add_le_add
      (mul_le_mul hw0 hAL (norm_nonneg _) hCw)
      (mul_le_mul hw2 (hDPb z hzs) (norm_nonneg _) (by positivity)))
  have hT2 : ‖(fderiv ℝ wallVelocityWeight y).smulRight (P y) -
      (fderiv ℝ wallVelocityWeight z).smulRight (P z)‖ ≤
        Cw * t * (K * B₁) + Cw * (CD * B₁ * t) :=
    (norm_smulRight_sub_smulRight_le _ _ _ _).trans (add_le_add
      (mul_le_mul hw3 (hPb y hys) (norm_nonneg _) (by positivity))
      (mul_le_mul hw1z hPL (norm_nonneg _) hCw))
  have hQ : ‖(wallStreamWeight y • fderiv ℝ ψ y + ψ y • fderiv ℝ wallStreamWeight y) -
      (wallStreamWeight z • fderiv ℝ ψ z + ψ z • fderiv ℝ wallStreamWeight z)‖ ≤
        (Cs * (CD * B₁ * t) + Cs * t * (K * B₁)) +
          (B₁ / 4 * (Cs * t) + K * B₁ * t * Cs) := by
    have heq : (wallStreamWeight y • fderiv ℝ ψ y + ψ y • fderiv ℝ wallStreamWeight y) -
        (wallStreamWeight z • fderiv ℝ ψ z + ψ z • fderiv ℝ wallStreamWeight z) =
        (wallStreamWeight y • fderiv ℝ ψ y - wallStreamWeight z • fderiv ℝ ψ z) +
          (ψ y • fderiv ℝ wallStreamWeight y - ψ z • fderiv ℝ wallStreamWeight z) := by abel
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_smul_sub_smul_le_add _ _ _ _).trans (add_le_add
        (mul_le_mul hs0 hDψL (norm_nonneg _) hCs) ?_)
      rw [hDψ z]
      exact mul_le_mul hs2 (hPb z hzs) (norm_nonneg _) (by positivity)
    · exact (norm_smul_sub_smul_le_add _ _ _ _).trans (add_le_add
        (mul_le_mul (hψb y hys) hs3 (norm_nonneg _) (by positivity))
        (mul_le_mul hψL hs1z (norm_nonneg _) (by positivity)))
  have hT3 : ‖(wallStreamWeight y • fderiv ℝ ψ y + ψ y • fderiv ℝ wallStreamWeight y).smulRight e -
      (wallStreamWeight z • fderiv ℝ ψ z + ψ z • fderiv ℝ wallStreamWeight z).smulRight e‖ ≤
        (Cs * (CD * B₁ * t) + Cs * t * (K * B₁)) +
          (B₁ / 4 * (Cs * t) + K * B₁ * t * Cs) := by
    refine (norm_smulRight_sub_smulRight_le _ _ _ _).trans ?_
    rw [sub_self, norm_zero, mul_zero, add_zero, PiLp.norm_single, norm_one, mul_one]
    exact hQ
  have hBt : B₁ * t ≤ B₁ * ℓ := mul_le_mul_of_nonneg_left htℓ hB0
  have hY : 0 ≤ Cw * CD + (Cw * K + Cw * CD) + (Cs * CD + Cs * K + Cs / 4 + K * Cs) := by
    positivity
  have hsplit : ∀ (A₁ A₂ B₁' B₂ C₁ C₂ : ℝ^2 →L[ℝ] ℝ^2),
      (A₁ + B₁' + C₁) - (A₂ + B₂ + C₂) = (A₁ - A₂) + (B₁' - B₂) + (C₁ - C₂) := by
    intros; abel
  rw [hsplit]
  calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (Cw * (CL * B₁ * ℓ) + Cw * t * (CD * B₁)) + (Cw * t * (K * B₁) + Cw * (CD * B₁ * t)) +
        ((Cs * (CD * B₁ * t) + Cs * t * (K * B₁)) + (B₁ / 4 * (Cs * t) + K * B₁ * t * Cs)) :=
      add_le_add (add_le_add hT1 hT2) hT3
    _ = Cw * CL * (B₁ * ℓ) +
        (Cw * CD + (Cw * K + Cw * CD) + (Cs * CD + Cs * K + Cs / 4 + K * Cs)) * (B₁ * t) := by
      ring
    _ ≤ Cw * CL * (B₁ * ℓ) +
        (Cw * CD + (Cw * K + Cw * CD) + (Cs * CD + Cs * K + Cs / 4 + K * Cs)) * (B₁ * ℓ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hBt hY)
    _ = _ := by rw [hℓ]; ring

end Euler.BoundaryBlowup
