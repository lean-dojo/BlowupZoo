/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityKato
public import PDE.Fluid.HalfPlaneSystem.APrioriHolder
public import PDE.Analysis.Calculus.HolderProduct
import PDE.Fluid.Incompressible.StreamVelocityNorm
import PDE.Analysis.Calculus.HolderInterpolation

/-!
# The Schauder estimate of the velocity near the wall

## Motivation

Is the derivative of the velocity of the cell Hölder continuous up to the wall when the
vorticity is, with a constant that is linear in the Hölder norm of the vorticity? The Hölder
a priori estimates of the local theory ask this of the velocity law (step 1 of the Euler
outline, the local theory near the wall; question `bb-euler`).

## The idea

For data `f` bounded by `B` and `α`-Hölder with constant `M` on the closed upper half-plane, the
derivative of the velocity `u = rescaledVelocity 1 φ` of a cell stream `φ` of `f` is bounded by
`C (M + B)` and `α`-Hölder with constant `C (M + B)` on the closed upper half-plane inside the
disc of radius `3/8`, with `C` depending only on `α`.

The bound is the homogeneous Kato bound at the level `η = A = M + B`, where the Osgood modulus
is at most `3 (M + B)`. For the Hölder bound, `D∇^⊥ψ = D u[χ Ω†] - D∇^⊥G[Z] - D u[p]` near the
wall, with `ψ = φ r^{1/2}` the weighted stream: the two Biot-Savart terms obey the Hölder bound
of the half-plane law for the Hölder data `χ Ω†` and `p`, and `D∇^⊥G[Z]` is Lipschitz by the
interior estimates of the harmonic potential `G[Z]`. The derivative of the velocity is
`r^{-1/2} D∇^⊥ψ + D(r^{-1/2}) ⊗ ∇^⊥ψ + D((2 r^{3/2})⁻¹ ψ) ⊗ e₀`, a sum of products of smooth
weights with `D∇^⊥ψ`, `∇^⊥ψ`, `∇ψ` and `ψ`, each bounded and Hölder with constants linear in
`M + B`.

## Main results

* `exists_norm_fderivWithin_rescaledVelocity_le_linear`: `|Du| ≤ C (M + B)` on the closed upper
  half-plane inside the disc of radius `3/8`, for **all** `α ∈ (0, 1)`, all data continuous on
  the closed upper half-plane, bounded by `B` and `α`-Hölder with constant `M` there, and all
  cell streams of the data at the scale one.
* `exists_norm_fderivWithin_rescaledVelocity_sub_le_holder`: the Schauder estimate
  `|Du(y) - Du(z)| ≤ C (M + B) |y - z|^α` there, the same scope.
* `exists_norm_fderiv_planarStreamVelocity_weightedStream_le_linear`,
  `exists_norm_fderiv_planarStreamVelocity_weightedStream_sub_le_holder`: the same two bounds
  for `D∇^⊥ψ` inside the disc of radius `ρ < a`, for **all** pairs of nested cutoffs.
* `exists_norm_fderiv_planarStreamVelocity_greenPotential_wallCommutator_sub_le`: `D∇^⊥G[Z]` is
  Lipschitz with constant `K B` inside the disc of radius `ρ < a` (**all** cutoffs).
* `osgoodModulus_two_mul_add_le`: the Osgood modulus at the level `η = A = L` is at most `3 L`.
  `norm_fderivRotation_apply`: the rotation of a derivative keeps the norm. Both hold for **all**
  arguments in their statements.

## Relations

The linear bounds are the homogeneous Kato bounds
`exists_norm_fderivWithin_rescaledVelocity_le_osgood` and
`exists_norm_fderiv_planarStreamVelocity_weightedStream_le_osgood` (`NearWallVelocityKato.lean`)
at one level. The representation is `fderiv_planarStreamVelocity_weightedStream_eq` (same file).
The Hölder bounds of the sources are `exists_abs_cutoffVorticity_sub_le` and
`exists_abs_wallPotential_sub_le_rpow`, and the formula for `Du` is `fderiv_rescaledVelocity_eq`
(`NearWallVelocityWeights.lean`). The Hölder estimate of the half-plane law is
`HalfPlaneSystem.isHolderVelocityLaw_halfPlaneVelocity` (`APrioriHolder.lean` in the folder
`PDE/Fluid/HalfPlaneSystem`).

`WallLawHolder.lean` uses the two theorems for the cut-off velocity and proves that the
velocity law of the wall satisfies `HalfPlaneSystem.IsHolderVelocityLaw`.

## What stays open

The constants `C` are not computed here; they depend on `α` only. The estimate is inside the
disc of radius `3/8`.
-/

@[expose] public noncomputable section

open Set Filter Metric GreenFunction SobolevSpace IncompressibleFlow
open scoped Topology
open PDE.Analysis (evenReflection evenReflection_of_nonneg continuous_evenReflection)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

variable {χ χ' f φ : ℝ^2 → ℝ} {a b a' b' B : ℝ}

/-- At the level `η = A = L` with `0 ≤ M ≤ L`, the Osgood modulus is at most `3 L`. -/
theorem osgoodModulus_two_mul_add_le {M L : ℝ} (hM : 0 ≤ M) (hML : M ≤ L) :
    PDE.Analysis.osgoodModulus (2 * L + M) L ≤ 3 * L := by
  have hL : 0 ≤ L := hM.trans hML
  rcases hL.eq_or_lt with h0 | hpos
  · rw [← h0, PDE.Analysis.osgoodModulus_zero]
    norm_num
  calc PDE.Analysis.osgoodModulus (2 * L + M) L ≤ PDE.Analysis.osgoodModulus (3 * L) L :=
        PDE.Analysis.osgoodModulus_le_osgoodModulus (by linarith) (by linarith) hL
    _ ≤ 3 * L := PDE.Analysis.osgoodModulus_le_of_le hL (by linarith)

/-- **The linear bound of the derivative of the velocity of the localized stream**, inside the
disc of radius `ρ < a`, with two cutoffs as in the Kato bound: `|D∇^⊥ψ| ≤ C (M + B)`. -/
theorem exists_norm_fderiv_planarStreamVelocity_weightedStream_le_linear
    (hχ : IsWallCutoff χ a b) (hχ' : IsWallCutoff χ' a' b') (hba : b < a') {ρ : ℝ}
    (hρ : ρ < a) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {B M : ℝ}, Continuous f → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) →
      IsRescaledStream 1 f φ → ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ ρ →
        ‖fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) x‖ ≤ C * (M + B) := by
  obtain ⟨C, hC, h⟩ :=
    exists_norm_fderiv_planarStreamVelocity_weightedStream_le_osgood hχ hχ' hba hρ hα hα1
  refine ⟨4 * C, by positivity, fun {f φ B M} hf hM hB hfH hφ x hx hxρ ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  have h1 := h hf hM (η := M + B) (fun y hy ↦ (hB y hy).trans (by linarith)) le_rfl hfH hφ x hx
    hxρ
  have h2 := osgoodModulus_two_mul_add_le hM (show M ≤ M + B by linarith)
  calc _ ≤ _ := h1
    _ ≤ C * (3 * (M + B) + (M + B)) := by gcongr
    _ = 4 * C * (M + B) := by ring

/-- **The derivative of the velocity of the commutator potential is Lipschitz** inside the disc
of radius `ρ < a`, with constant `K B`: `G[Z]` is harmonic there, so its third derivatives are
bounded by the interior estimates. -/
theorem exists_norm_fderiv_planarStreamVelocity_greenPotential_wallCommutator_sub_le
    (hχ : IsWallCutoff χ a b) {ρ : ℝ} (hρ : ρ < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f φ : ℝ^2 → ℝ} {B : ℝ}, IsRescaledStream 1 f φ → Continuous f →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → ∀ y z : ℝ^2, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
        ‖fderiv ℝ (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) y -
          fderiv ℝ (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) z‖ ≤
            K * B * ‖y - z‖ := by
  have haρ : 0 < a - ρ := by linarith
  set r := (a - ρ) / 6 with hrdef
  have hr : 0 < r := by positivity
  set K := 2 * (2 ^ 3 * (wallSourceConst b + 1 / 4)) / r ^ 3
  have hK : 0 ≤ K := by
    have := wallSourceConst_nonneg b
    positivity
  refine ⟨K, hK, fun {f φ B} hφ hf hB y z hy hz ↦ ?_⟩
  set Q := planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))
  have hball : ∀ x : ℝ^2, ‖x‖ ≤ ρ → closedBall x (((3 : ℕ) : ℝ) * r) ⊆ ball 0 a := by
    intro x hx w hw
    rw [mem_closedBall] at hw
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' w x
    rw [← dist_eq_norm] at this
    push_cast at hw
    linarith
  have hQ2 : ∀ x : ℝ^2, ‖x‖ ≤ ρ → ContDiffAt ℝ 2 Q x := fun x hx ↦
    contDiffAt_planarStreamVelocity_greenPotential_wallCommutator hχ hφ.contDiff
      (hx.trans_lt hρ) 2
  have hbound : ∀ x ∈ closedBall (0 : ℝ^2) ρ, ‖fderiv ℝ (fderiv ℝ Q) x‖ ≤ K * B := by
    intro x hx
    have hxρ : ‖x‖ ≤ ρ := by simpa using hx
    have hG : ContDiffAt ℝ (((2 : ℕ) : WithTop ℕ∞) + 1)
        (halfSpaceGreenPotential (wallCommutator χ φ)) x :=
      ((contDiffOn_greenPotential_wallCommutator hχ hφ.contDiff).contDiffAt
        (isOpen_ball.mem_nhds (by simpa using hxρ.trans_lt hρ))).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have h := norm_iteratedFDeriv_planarStreamVelocity_le hG
    have hZ := norm_iteratedFDeriv_greenPotential_wallCommutator_le hχ hφ hf hB 3 hr
      (hball x hxρ)
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    calc _ ≤ _ := h
      _ ≤ 2 * (2 ^ 3 * ((wallSourceConst b + 1 / 4) * B) / r ^ 3) := by gcongr
      _ = K * B := by ring
  have hd : ∀ x ∈ closedBall (0 : ℝ^2) ρ, DifferentiableAt ℝ (fderiv ℝ Q) x := fun x hx ↦
    ((hQ2 x (by simpa using hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  exact (convex_closedBall (0 : ℝ^2) ρ).norm_image_sub_le_of_norm_fderiv_le hd hbound
    (by simpa using hz) (by simpa using hy)

/-- **The Hölder bound of the derivative of the velocity of the localized stream**, inside the
disc of radius `ρ < a`, with two cutoffs as in the Kato bound: for continuous data bounded by `B`
and `α`-Hölder with constant `M` on the closed upper half-plane,
`|D∇^⊥ψ(y) - D∇^⊥ψ(z)| ≤ C (M + B) |y - z|^α`. -/
theorem exists_norm_fderiv_planarStreamVelocity_weightedStream_sub_le_holder
    (hχ : IsWallCutoff χ a b) (hχ' : IsWallCutoff χ' a' b') (hba : b < a') {ρ : ℝ}
    (hρ : ρ < a) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {B M : ℝ}, Continuous f → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) →
      IsRescaledStream 1 f φ → ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
        ‖fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) y -
          fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) z‖ ≤
            C * (M + B) * ‖y - z‖ ^ α := by
  -- Hölder constants of the two sources and the Lipschitz constant of the commutator term.
  obtain ⟨cg, hcg, hgH⟩ := exists_abs_cutoffVorticity_sub_le hχ hα hα1.le
  obtain ⟨cp, hcp, hpH⟩ := exists_abs_wallPotential_sub_le_rpow hχ hχ' hba hα hα1.le
  obtain ⟨K, hK, hQL⟩ :=
    exists_norm_fderiv_planarStreamVelocity_greenPotential_wallCommutator_sub_le hχ hρ
  have hL := HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity 1
  have hH := HalfPlaneSystem.isHolderVelocityLaw_halfPlaneVelocity 1
  set H := 844 / (α * (1 - α))
  have hH0 : 0 ≤ H := div_nonneg (by norm_num) (mul_nonneg hα.le (by linarith))
  set c₀ := 3 / (16 * (1 - b) ^ 2)
  have hc₀ : 0 ≤ c₀ := by positivity
  set K₂ := 128 * (wallSourceConst b + 1 / 4) / (a - ρ) ^ 2
  have hK₂ : 0 ≤ K₂ := by
    have := wallSourceConst_nonneg b
    positivity
  refine ⟨H * (cg + 1) + H * (cp + c₀) + (K + 2 * K₂), by positivity, ?_⟩
  intro f φ B M hf hM hB hfH hφ y z hy hz hyρ hzρ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y hy)
  have hb1 : b ≤ 1 := hχ.lt_one.le
  set g : ℝ^2 → ℝ := fun y ↦ χ y * weightedVorticity 1 f y
  set Q := planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))
  have hgc : ContinuousOn g H̄ := (continuous_cutoffVorticity hχ hf).continuousOn
  have hgR : ∀ y : ℝ^2, 0 ≤ y 1 → b < ‖y‖ → g y = 0 :=
    fun _ _ hy ↦ cutoffVorticity_eq_zero hχ f hy.le
  have hgH' := hgH hM hB hfH
  have hpc : ContinuousOn (wallPotential χ φ) H̄ :=
    (contDiff_wallPotential hχ hφ.contDiff).continuous.continuousOn
  have hpR : ∀ y : ℝ^2, 0 ≤ y 1 → b < ‖y‖ → wallPotential χ φ y = 0 :=
    fun _ _ hy ↦ wallPotential_eq_zero hχ φ hy.le
  have hpH' := hpH hf hB hφ
  -- The representation `D∇^⊥ψ = D u[χ Ω†] - D∇^⊥G[Z] - D u[p]` on the half-disc.
  have heq : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ ρ →
      fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) x =
        fderivWithin ℝ (halfPlaneVelocity g) H̄ x - fderiv ℝ Q x -
          fderivWithin ℝ (halfPlaneVelocity (wallPotential χ φ)) H̄ x := fun x hx hxρ ↦
    fderiv_planarStreamVelocity_weightedStream_eq hχ hφ hf hx (hxρ.trans_lt hρ)
      ((hL.contDiffOn_one hα hα1 hb1 hgc hgR hgH').differentiableOn one_ne_zero x hx)
      ((hL.contDiffOn_one hα hα1 hb1 hpc hpR hpH').differentiableOn one_ne_zero x hx)
  -- The Hölder estimate of the half-plane law for the two Biot-Savart terms.
  have hg := hH.norm_fderivWithin_sub_le hα hα1 hb1 hgc hgR hgH'
    (fun w hw ↦ abs_cutoffVorticity_le hχ hB hw) y z hy hz
  have hp := hH.norm_fderivWithin_sub_le hα hα1 hb1 hpc hpR hpH'
    (fun w hw ↦ abs_wallPotential_le hχ hφ hB hw) y z hy hz
  -- The commutator term is bounded and Lipschitz, hence `α`-Hölder.
  have hQ : ‖fderiv ℝ Q y - fderiv ℝ Q z‖ ≤ (K * B + 2 * (K₂ * B)) * ‖y - z‖ ^ α := by
    have h := PDE.Analysis.norm_sub_le_max_mul_rpow (S := closedBall (0 : ℝ^2) ρ)
      (f := fderiv ℝ Q) (L := K * B) (M := K₂ * B)
      (fun w hw w' hw' ↦ by
        rw [dist_eq_norm]; exact hQL hφ hf hB w w' (by simpa using hw) (by simpa using hw'))
      (fun w hw ↦ norm_fderiv_planarStreamVelocity_greenPotential_wallCommutator_le hχ hφ hf hB
        hρ (by simpa using hw)) hα.le hα1.le (by simpa using hyρ) (by simpa using hzρ)
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (max_le_add_of_nonneg (by positivity)
      (by positivity)) (by positivity))
  rw [heq y hy hyρ, heq z hz hzρ]
  have hsplit : fderivWithin ℝ (halfPlaneVelocity g) H̄ y - fderiv ℝ Q y -
        fderivWithin ℝ (halfPlaneVelocity (wallPotential χ φ)) H̄ y -
      (fderivWithin ℝ (halfPlaneVelocity g) H̄ z - fderiv ℝ Q z -
        fderivWithin ℝ (halfPlaneVelocity (wallPotential χ φ)) H̄ z) =
      (fderivWithin ℝ (halfPlaneVelocity g) H̄ y - fderivWithin ℝ (halfPlaneVelocity g) H̄ z) -
        (fderiv ℝ Q y - fderiv ℝ Q z) -
        (fderivWithin ℝ (halfPlaneVelocity (wallPotential χ φ)) H̄ y -
          fderivWithin ℝ (halfPlaneVelocity (wallPotential χ φ)) H̄ z) := by abel
  rw [hsplit]
  have hd := Real.rpow_nonneg (norm_nonneg (y - z)) α
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ H * (cg * (M + B) + B) * ‖y - z‖ ^ α + (K * B + 2 * (K₂ * B)) * ‖y - z‖ ^ α +
        H * (cp * B + c₀ * B) * ‖y - z‖ ^ α := add_le_add (add_le_add hg hQ) hp
    _ ≤ (H * (cg + 1) + H * (cp + c₀) + (K + 2 * K₂)) * (M + B) * ‖y - z‖ ^ α := by
      have hBM : B ≤ M + B := by linarith
      have e1 : H * (cg * (M + B) + B) ≤ H * (cg + 1) * (M + B) := by
        have : cg * (M + B) + B ≤ (cg + 1) * (M + B) := by nlinarith
        calc H * (cg * (M + B) + B) ≤ H * ((cg + 1) * (M + B)) :=
              mul_le_mul_of_nonneg_left this hH0
          _ = _ := by ring
      have e2 : K * B + 2 * (K₂ * B) ≤ (K + 2 * K₂) * (M + B) := by nlinarith
      have e3 : H * (cp * B + c₀ * B) ≤ H * (cp + c₀) * (M + B) := by
        have : cp * B + c₀ * B ≤ (cp + c₀) * (M + B) := by nlinarith
        calc H * (cp * B + c₀ * B) ≤ H * ((cp + c₀) * (M + B)) :=
              mul_le_mul_of_nonneg_left this hH0
          _ = _ := by ring
      nlinarith [mul_le_mul_of_nonneg_right e1 hd, mul_le_mul_of_nonneg_right e2 hd,
        mul_le_mul_of_nonneg_right e3 hd]

/-! ### The velocity -/

/-- **The linear bound of the derivative of the velocity near the wall**: for data bounded by `B`
and `α`-Hölder with constant `M` on the closed upper half-plane, `|Du| ≤ C (M + B)` on the closed
upper half-plane inside the disc of radius `3/8`. The Schauder estimate needs a bound without
a logarithm. Proof: the homogeneous Kato bound at the level `η = A = M + B`, where the Osgood
modulus is at most `3 (M + B)`. -/
theorem exists_norm_fderivWithin_rescaledVelocity_le_linear {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {B M : ℝ}, ContinuousOn f H̄ → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) →
      IsRescaledStream 1 f φ → ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 3 / 8 →
        ‖fderivWithin ℝ (rescaledVelocity 1 φ) H̄ x‖ ≤ C * (M + B) := by
  obtain ⟨C, hC, h⟩ := exists_norm_fderivWithin_rescaledVelocity_le_osgood hα hα1
  refine ⟨4 * C, by positivity, fun {f φ B M} hf hM hB hfH hφ x hx hx3 ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  have h1 := h hf hfH hM (η := M + B) (fun y hy ↦ (hB y hy).trans (by linarith)) le_rfl hφ x hx
    hx3
  have h2 := osgoodModulus_two_mul_add_le hM (show M ≤ M + B by linarith)
  calc _ ≤ _ := h1
    _ ≤ C * (3 * (M + B) + (M + B)) := by gcongr
    _ = 4 * C * (M + B) := by ring

/-- `fderivRotation` preserves norms. -/
theorem norm_fderivRotation_apply (L : ℝ^2 →L[ℝ] ℝ) : ‖fderivRotation L‖ = ‖L‖ := by
  have h := norm_planarStreamVelocity_eq (⇑L) 0
  rwa [planarStreamVelocity_eq_fderivRotation, ContinuousLinearMap.fderiv] at h

/-- **The Schauder estimate of the velocity near the wall**: for data bounded by `B` and
`α`-Hölder with constant `M` on the closed upper half-plane, the derivative of the velocity of a
cell stream is `α`-Hölder with constant `C (M + B)` on the closed upper half-plane inside the disc
of radius `3/8`, the derivatives taken within the closed upper half-plane.

It matters because the Hölder a priori estimates of the local theory ask it of the velocity law.
Proof: `Du` is a sum of products of the smooth weights `r^{-1/2}` and `(2 r^{3/2})⁻¹` and their
derivatives with `D∇^⊥ψ`, `∇^⊥ψ`, `∇ψ` and `ψ`. The first factor is Hölder by the estimate of
the localized stream; the others are bounded and Lipschitz, hence Hölder, with constants linear
in `M + B`. The Hölder bound of a product of two bounded Hölder functions gives each term. -/
theorem exists_norm_fderivWithin_rescaledVelocity_sub_le_holder {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {B M : ℝ}, ContinuousOn f H̄ → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) →
      IsRescaledStream 1 f φ → ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → ‖y‖ ≤ 3 / 8 → ‖z‖ ≤ 3 / 8 →
        ‖fderivWithin ℝ (rescaledVelocity 1 φ) H̄ y - fderivWithin ℝ (rescaledVelocity 1 φ) H̄ z‖ ≤
          C * (M + B) * ‖y - z‖ ^ α := by
  obtain ⟨χ₁, hχ₁⟩ := exists_isWallCutoff (a := 11 / 16) (b := 3 / 4) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨χ₀, hχ₀⟩ := exists_isWallCutoff (a := 13 / 16) (b := 7 / 8) (by norm_num)
    (by norm_num) (by norm_num)
  have h38 : (3 / 8 : ℝ) < 11 / 16 := by norm_num
  obtain ⟨SP, hSP0, hSP⟩ :=
    exists_norm_fderiv_planarStreamVelocity_weightedStream_le_linear hχ₁ hχ₀ (by norm_num) h38
      hα hα1
  obtain ⟨CP, hCP0, hCP⟩ :=
    exists_norm_fderiv_planarStreamVelocity_weightedStream_sub_le_holder hχ₁ hχ₀ (by norm_num)
      h38 hα hα1
  obtain ⟨Cw, hCw0, hCw⟩ := exists_lipschitz_wallVelocityWeight
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_lipschitz_wallStreamWeight
  set KP := wallSourceConst (3 / 4) + 4 * (wallSourceConst (3 / 4) + 1 / 4) / (11 / 16 - 3 / 8)
  have hKP : 0 ≤ KP := by norm_num [KP, wallSourceConst]
  set Ctot := Cw * CP + SP * (3 * Cw) + (3 * Cw) * KP + Cw * (SP + 2 * KP) +
    (C₃ * (SP + 2 * KP) + KP * (3 * C₃)) + (1 / 4 * (3 * C₃) + C₃ * (KP + 2 * (1 / 4)))
    with hCtot
  refine ⟨Ctot, by positivity, ?_⟩
  intro f φ B M hf hM hB hfH hφ y z hy hz hy3 hz3
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y hy)
  set L := M + B with hLdef
  have hL0 : 0 ≤ L := by positivity
  -- the even extension is continuous and has the same stream
  set F := evenReflection f
  have hF : Continuous F := continuous_evenReflection hf
  have hFe : ∀ w : ℝ^2, 0 ≤ w 1 → F w = f w := fun _ hw ↦ evenReflection_of_nonneg hw
  have hFB : ∀ w : ℝ^2, 0 ≤ w 1 → |F w| ≤ B := fun w hw ↦ by rw [hFe w hw]; exact hB w hw
  have hFL : ∀ w : ℝ^2, 0 ≤ w 1 → |F w| ≤ L := fun w hw ↦ (hFB w hw).trans (by linarith)
  have hFH : ∀ w w' : ℝ^2, 0 ≤ w 1 → 0 ≤ w' 1 → |F w - F w'| ≤ M * ‖w - w'‖ ^ α :=
    fun w w' hw hw' ↦ by rw [hFe w hw, hFe w' hw']; exact hfH w w' hw hw'
  have hφF := hφ.evenReflection
  have hφ2 := hφ.contDiff
  set S : Set (ℝ^2) := H̄ ∩ closedBall 0 (3 / 8)
  have hSc : Convex ℝ S :=
    (convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).isLinear 0).inter
      (convex_closedBall _ _)
  have hmem {w : ℝ^2} (hw : 0 ≤ w 1) (hw3 : ‖w‖ ≤ 3 / 8) : w ∈ S := ⟨hw, by simpa using hw3⟩
  have hS3 {w : ℝ^2} (hw : w ∈ S) : ‖w‖ ≤ 3 / 8 := by simpa using hw.2
  set ψ := weightedStream 1 φ
  set P := planarStreamVelocity ψ
  have hψ2 : ∀ w ∈ S, ContDiffAt ℝ 2 ψ w := fun w hw ↦
    contDiffAt_weightedStream one_pos hφ2 (by linarith [hS3 hw])
  have hPd : ∀ w ∈ S, DifferentiableAt ℝ P w := fun w hw ↦
    (contDiffAt_planarStreamVelocity (n := 1) ((hψ2 w hw).of_le (by norm_num))).differentiableAt
      one_ne_zero
  -- bounds on `S`
  have bDP : ∀ w ∈ S, ‖fderiv ℝ P w‖ ≤ SP * L := fun w hw ↦
    hSP hF hM hFB hFH hφF w hw.1 (hS3 hw)
  have bP : ∀ w ∈ S, ‖P w‖ ≤ KP * L := fun w hw ↦
    (norm_planarStreamVelocity_weightedStream_le hχ₁ hφF hF hFL h38 hw.1 (hS3 hw))
  have bψ : ∀ w ∈ S, ‖ψ w‖ ≤ 1 / 4 * L := fun w hw ↦ by
    rw [Real.norm_eq_abs]
    have := abs_weightedStream_le hφF hFL hw.1 (by linarith [hS3 hw])
    linarith
  have bDψ : ∀ w ∈ S, ‖fderiv ℝ ψ w‖ ≤ KP * L := fun w hw ↦ by
    rw [← norm_planarStreamVelocity_eq]; exact bP w hw
  have lP : ∀ w ∈ S, ∀ w' ∈ S, ‖P w - P w'‖ ≤ SP * L * ‖w - w'‖ := fun w hw w' hw' ↦
    hSc.norm_image_sub_le_of_norm_fderiv_le hPd bDP hw' hw
  have lDψ : ∀ w ∈ S, ∀ w' ∈ S, ‖fderiv ℝ ψ w - fderiv ℝ ψ w'‖ ≤ SP * L * ‖w - w'‖ :=
    fun w hw w' hw' ↦ by
      rw [← norm_fderivRotation_apply, map_sub, ← planarStreamVelocity_eq_fderivRotation,
        ← planarStreamVelocity_eq_fderivRotation]
      exact lP w hw w' hw'
  have lψ : ∀ w ∈ S, ∀ w' ∈ S, ‖ψ w - ψ w'‖ ≤ KP * L * ‖w - w'‖ := fun w hw w' hw' ↦
    hSc.norm_image_sub_le_of_norm_fderiv_le
      (fun v hv ↦ (hψ2 v hv).differentiableAt (by norm_num)) bDψ hw' hw
  -- Hölder bounds on `S`
  have hPH := hCP hF hM hFB hFH hφF
  have hdα := Real.rpow_nonneg (norm_nonneg (y - z)) α
  have hyS := hmem hy hy3
  have hzS := hmem hz hz3
  -- the Hölder constant `max a (2 b)` of an `a`-Lipschitz map bounded by `b` is at most `a + 2 b`
  have hmax : ∀ {a b r : ℝ} {w w' : ℝ^2}, 0 ≤ a → 0 ≤ b →
      r ≤ max a (2 * b) * dist w w' ^ α → r ≤ (a + 2 * b) * ‖w - w'‖ ^ α := fun ha hb h ↦ by
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (max_le_add_of_nonneg ha (by positivity))
      (by positivity))
  have Hw : ∀ w ∈ S, ∀ w' ∈ S, |wallVelocityWeight w - wallVelocityWeight w'| ≤
      (Cw + 2 * Cw) * ‖w - w'‖ ^ α := fun w hw w' hw' ↦ by
    rw [← Real.norm_eq_abs]
    exact hmax hCw0 hCw0 (PDE.Analysis.norm_sub_le_max_mul_rpow
      (fun v hv v' hv' ↦ by
        rw [Real.norm_eq_abs, dist_eq_norm]; exact (hCw v v' (hS3 hv) (hS3 hv')).2.2.1)
      (fun v hv ↦ by rw [Real.norm_eq_abs]; exact (hCw v v (hS3 hv) (hS3 hv)).1)
      hα.le hα1.le hw hw')
  have HDw : ∀ w ∈ S, ∀ w' ∈ S, ‖fderiv ℝ wallVelocityWeight w - fderiv ℝ wallVelocityWeight w'‖ ≤
      (Cw + 2 * Cw) * ‖w - w'‖ ^ α := fun w hw w' hw' ↦
    hmax hCw0 hCw0 (PDE.Analysis.norm_sub_le_max_mul_rpow
      (fun v hv v' hv' ↦ by rw [dist_eq_norm]; exact (hCw v v' (hS3 hv) (hS3 hv')).2.2.2)
      (fun v hv ↦ (hCw v v (hS3 hv) (hS3 hv)).2.1) hα.le hα1.le hw hw')
  have Hw₃ : ∀ w ∈ S, ∀ w' ∈ S, |wallStreamWeight w - wallStreamWeight w'| ≤
      (C₃ + 2 * C₃) * ‖w - w'‖ ^ α := fun w hw w' hw' ↦ by
    rw [← Real.norm_eq_abs]
    exact hmax hC₃0 hC₃0 (PDE.Analysis.norm_sub_le_max_mul_rpow
      (fun v hv v' hv' ↦ by
        rw [Real.norm_eq_abs, dist_eq_norm]; exact (hC₃ v v' (hS3 hv) (hS3 hv')).2.2.1)
      (fun v hv ↦ by rw [Real.norm_eq_abs]; exact (hC₃ v v (hS3 hv) (hS3 hv)).1)
      hα.le hα1.le hw hw')
  have HDw₃ : ∀ w ∈ S, ∀ w' ∈ S, ‖fderiv ℝ wallStreamWeight w - fderiv ℝ wallStreamWeight w'‖ ≤
      (C₃ + 2 * C₃) * ‖w - w'‖ ^ α := fun w hw w' hw' ↦
    hmax hC₃0 hC₃0 (PDE.Analysis.norm_sub_le_max_mul_rpow
      (fun v hv v' hv' ↦ by rw [dist_eq_norm]; exact (hC₃ v v' (hS3 hv) (hS3 hv')).2.2.2)
      (fun v hv ↦ (hC₃ v v (hS3 hv) (hS3 hv)).2.1) hα.le hα1.le hw hw')
  have HP : ∀ w ∈ S, ∀ w' ∈ S, ‖P w - P w'‖ ≤ (SP * L + 2 * (KP * L)) * ‖w - w'‖ ^ α :=
    fun w hw w' hw' ↦ hmax (by positivity) (by positivity) (PDE.Analysis.norm_sub_le_max_mul_rpow
      (fun v hv v' hv' ↦ by rw [dist_eq_norm]; exact lP v hv v' hv') bP hα.le hα1.le hw hw')
  have HDψ : ∀ w ∈ S, ∀ w' ∈ S, ‖fderiv ℝ ψ w - fderiv ℝ ψ w'‖ ≤
      (SP * L + 2 * (KP * L)) * ‖w - w'‖ ^ α := fun w hw w' hw' ↦
    hmax (by positivity) (by positivity) (PDE.Analysis.norm_sub_le_max_mul_rpow
      (fun v hv v' hv' ↦ by rw [dist_eq_norm]; exact lDψ v hv v' hv') bDψ hα.le hα1.le hw hw')
  have Hψ : ∀ w ∈ S, ∀ w' ∈ S, |ψ w - ψ w'| ≤ (KP * L + 2 * (1 / 4 * L)) * ‖w - w'‖ ^ α :=
    fun w hw w' hw' ↦ by
      rw [← Real.norm_eq_abs]
      exact hmax (by positivity) (by positivity) (PDE.Analysis.norm_sub_le_max_mul_rpow
        (fun v hv v' hv' ↦ by rw [dist_eq_norm]; exact lψ v hv v' hv') bψ hα.le hα1.le hw hw')
  have HDP : ∀ w ∈ S, ∀ w' ∈ S, ‖fderiv ℝ P w - fderiv ℝ P w'‖ ≤ CP * L * ‖w - w'‖ ^ α :=
    fun w hw w' hw' ↦ hPH w w' hw.1 hw'.1 (hS3 hw) (hS3 hw')
  -- the three terms
  have T1 := PDE.Analysis.norm_smul_sub_smul_le (S := S) (h := wallVelocityWeight)
    (F := fderiv ℝ P) (fun w hw ↦ (hCw w w (hS3 hw) (hS3 hw)).1) bDP Hw HDP hyS hzS
  have T2a : ‖(fderiv ℝ wallVelocityWeight y - fderiv ℝ wallVelocityWeight z).smulRight (P y)‖ ≤
      (3 * Cw) * KP * L * ‖y - z‖ ^ α := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc _ ≤ ((Cw + 2 * Cw) * ‖y - z‖ ^ α) * (KP * L) :=
          mul_le_mul (HDw y hyS z hzS) (bP y hyS) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have T2b : ‖(fderiv ℝ wallVelocityWeight z).smulRight (P y - P z)‖ ≤
      Cw * (SP + 2 * KP) * L * ‖y - z‖ ^ α := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc _ ≤ Cw * ((SP * L + 2 * (KP * L)) * ‖y - z‖ ^ α) :=
          mul_le_mul (hCw z z hz3 hz3).2.1 (HP y hyS z hzS) (norm_nonneg _) hCw0
      _ = _ := by ring
  have T3a := PDE.Analysis.norm_smul_sub_smul_le (S := S) (h := wallStreamWeight)
    (F := fderiv ℝ ψ) (fun w hw ↦ (hC₃ w w (hS3 hw) (hS3 hw)).1) bDψ Hw₃ HDψ hyS hzS
  have T3b := PDE.Analysis.norm_smul_sub_smul_le (S := S) (h := ψ)
    (F := fderiv ℝ wallStreamWeight) (fun w hw ↦ by rw [← Real.norm_eq_abs]; exact bψ w hw)
    (fun w hw ↦ (hC₃ w w (hS3 hw) (hS3 hw)).2.1) Hψ HDw₃ hyS hzS
  -- assemble
  have hy1 : y 1 < 1 := by
    have := (le_abs_self (y 1)).trans (by simpa using PiLp.norm_apply_le y 1 : |y 1| ≤ ‖y‖)
    linarith
  have hz1 : z 1 < 1 := by
    have := (le_abs_self (z 1)).trans (by simpa using PiLp.norm_apply_le z 1 : |z 1| ≤ ‖z‖)
    linarith
  rw [((contDiffAt_rescaledVelocity hφ2 hy1).differentiableAt one_ne_zero).fderivWithin
      (uniqueDiffOn_closedUpper y hy),
    ((contDiffAt_rescaledVelocity hφ2 hz1).differentiableAt one_ne_zero).fderivWithin
      (uniqueDiffOn_closedUpper z hz),
    fderiv_rescaledVelocity_eq hφ2 (by linarith), fderiv_rescaledVelocity_eq hφ2 (by linarith)]
  set e₀ : ℝ^2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hsplit :
      wallVelocityWeight y • fderiv ℝ P y + (fderiv ℝ wallVelocityWeight y).smulRight (P y) +
          (wallStreamWeight y • fderiv ℝ ψ y + ψ y • fderiv ℝ wallStreamWeight y).smulRight e₀ -
        (wallVelocityWeight z • fderiv ℝ P z + (fderiv ℝ wallVelocityWeight z).smulRight (P z) +
          (wallStreamWeight z • fderiv ℝ ψ z + ψ z • fderiv ℝ wallStreamWeight z).smulRight e₀) =
      (wallVelocityWeight y • fderiv ℝ P y - wallVelocityWeight z • fderiv ℝ P z) +
        ((fderiv ℝ wallVelocityWeight y - fderiv ℝ wallVelocityWeight z).smulRight (P y) +
          (fderiv ℝ wallVelocityWeight z).smulRight (P y - P z)) +
        ((wallStreamWeight y • fderiv ℝ ψ y - wallStreamWeight z • fderiv ℝ ψ z) +
          (ψ y • fderiv ℝ wallStreamWeight y - ψ z • fderiv ℝ wallStreamWeight z)).smulRight
            e₀ := by
    ext v : 1
    simp only [sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    module
  rw [hsplit]
  set d := ‖y - z‖ ^ α
  have hT3 := norm_add_le (wallStreamWeight y • fderiv ℝ ψ y - wallStreamWeight z • fderiv ℝ ψ z)
    (ψ y • fderiv ℝ wallStreamWeight y - ψ z • fderiv ℝ wallStreamWeight z)
  calc _ ≤ ‖wallVelocityWeight y • fderiv ℝ P y - wallVelocityWeight z • fderiv ℝ P z‖ +
        (‖(fderiv ℝ wallVelocityWeight y - fderiv ℝ wallVelocityWeight z).smulRight (P y)‖ +
          ‖(fderiv ℝ wallVelocityWeight z).smulRight (P y - P z)‖) +
        (‖wallStreamWeight y • fderiv ℝ ψ y - wallStreamWeight z • fderiv ℝ ψ z‖ +
          ‖ψ y • fderiv ℝ wallStreamWeight y - ψ z • fderiv ℝ wallStreamWeight z‖) := by
        refine (norm_add₃_le).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply, he₀, mul_one]
        gcongr
        exact norm_add_le _ _
    _ ≤ (Cw * (CP * L) + SP * L * (Cw + 2 * Cw)) * d + (3 * Cw * KP * L * d +
          Cw * (SP + 2 * KP) * L * d) + ((C₃ * (SP * L + 2 * (KP * L)) +
            KP * L * (C₃ + 2 * C₃)) * d + (1 / 4 * L * (C₃ + 2 * C₃) +
              C₃ * (KP * L + 2 * (1 / 4 * L))) * d) := by
        gcongr
    _ = Ctot * L * d := by rw [hCtot]; ring

end Euler.BoundaryBlowup
