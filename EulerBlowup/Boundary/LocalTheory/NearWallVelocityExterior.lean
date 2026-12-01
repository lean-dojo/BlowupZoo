/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityKato
public import PDE.Fluid.Incompressible.HalfPlane.VelocityOffSupport

/-!
# The velocity near the wall away from the support of the vorticity

## Motivation

How large is the derivative of the velocity of the cell between the radii `1/4` and `3/8`, where
the vorticity vanishes? The continuation criterion of the physical system measures the velocity
gradient only inside the half-disc of radius `1/4`, so the gradient outside it has to be bounded
by the size of the vorticity alone (step 1 of the Euler outline, the local theory near the wall;
question `bb-euler`).

## The idea

For data `f` vanishing on the closed upper half-plane outside the disc of radius `1/16` and
bounded by `B` there, the velocity of the cell stream satisfies
`|Du| ≤ C (1 + B log (2 + B) + B)` on the closed upper half-plane between the radii `1/4` and
`3/8`, with no Hölder constant of `f`. In the decomposition
`D∇^⊥ψ = D u[χ Ω†] - D∇^⊥G[Z] - D u[p]` of the weighted stream `ψ = φ r^{1/2}` the first term is
bounded by the interior estimates of the harmonic stream `G[χ Ω†]` outside the support, and the
potential `p` is Lipschitz with constant `C B`, so that its Kato bound involves `B` only. The
term of the commutator `Z` is bounded by `C B` as in the Kato bounds.

## Main results

* `exists_norm_fderivWithin_rescaledVelocity_le_exterior`: there is a constant `C ≥ 0` such that
  for **all** data `f` continuous on the closed upper half-plane, vanishing there outside the
  disc of radius `1/16` and bounded by `B`, and all cell streams `φ` of `f` at the scale one,
  `|Du| ≤ C (1 + B log (2 + B) + B)` at the points of the closed upper half-plane with
  `1/4 ≤ |x| ≤ 3/8`.

## Relations

The decomposition with the bound of `D∇^⊥G[Z]` is
`norm_fderiv_planarStreamVelocity_weightedStream_le` (`NearWallVelocityKato.lean`). The bounds of
the sources and of the stream are `abs_cutoffVorticity_le`, `abs_wallPotential_le`,
`abs_weightedStream_le` and `norm_planarStreamVelocity_weightedStream_le`
(`NearWallVelocityStream.lean`). The Hölder bound of `p` is
`exists_abs_wallPotential_sub_le_rpow` and the passage from the weighted stream to the velocity
is `exists_norm_fderiv_rescaledVelocity_le` (`NearWallVelocityWeights.lean`). The Kato bound of
the Biot-Savart velocity of `p` is a field of the half-plane law
`HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity`.

The theorem differs from `exists_norm_fderivWithin_rescaledVelocity_le`
(`NearWallVelocityKato.lean`), which holds in the whole half-disc of radius `3/8` and has the
Hölder constant of `f` inside the logarithm. `WellPosednessContinuation.lean` uses the theorem in
`exists_iSup_fderivWithin_wallLaw_le` to compare the continuation criterion of the half-plane
system with that of the physical system.

## What stays open

The constant `C` is not computed. The radii `1/16`, `1/4` and `3/8` are those of the local
theory; other radii are not treated.
-/

@[expose] public noncomputable section

open Set Filter Metric GreenFunction SobolevSpace IncompressibleFlow
open scoped Topology
open PDE.Analysis (evenReflection evenReflection_of_nonneg continuous_evenReflection)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-- **The velocity near the wall away from the vorticity.** For data `f` continuous on the
closed upper half-plane, vanishing there outside the disc of radius `1/16` and bounded by `B`
there, the velocity of the cell stream satisfies `|Du| ≤ C (1 + B log (2 + B) + B)` on the closed
upper half-plane between the radii `1/4` and `3/8`, the derivative taken within the closed upper
half-plane.

It matters for the continuation criterion, which controls the velocity gradient only inside the
half-disc of radius `1/4`. Proof: in the representation of the weighted stream, the Green
potential of the localized vorticity is harmonic near `x`, so interior estimates bound the
derivative of its velocity by a constant times `B`; the potential source is Hölder with constant
`C B`, so its Kato bound has `B` in the logarithm; the commutator term is bounded by `C B`. -/
theorem exists_norm_fderivWithin_rescaledVelocity_le_exterior :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {B : ℝ}, ContinuousOn f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → 1 / 16 < ‖y‖ → f y = 0) →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → IsRescaledStream 1 f φ →
      ∀ x : ℝ^2, 0 ≤ x 1 → 1 / 4 ≤ ‖x‖ → ‖x‖ ≤ 3 / 8 →
        ‖fderivWithin ℝ (rescaledVelocity 1 φ) H̄ x‖ ≤
          C * (1 + B * Real.log (2 + B) + B) := by
  obtain ⟨χ₁, hχ₁⟩ := exists_isWallCutoff (a := 11 / 16) (b := 3 / 4) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨χ₀, hχ₀⟩ := exists_isWallCutoff (a := 13 / 16) (b := 7 / 8) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨cp, hcp, hpH⟩ := exists_abs_wallPotential_sub_le_rpow hχ₁ hχ₀ (by norm_num)
    (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Cw, hCw, hw⟩ := exists_norm_fderiv_rescaledVelocity_le
  have hL := HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity 1
  set CL := HalfPlaneSystem.biotSavartConst 1 0 (1 / 2)
  have hCL : 0 ≤ CL := hL.const_nonneg 0 (1 / 2)
  set c₀ : ℝ := 3 / (16 * (1 - 3 / 4) ^ 2)
  have hc₀ : 0 ≤ c₀ := by positivity
  set K₂ := 128 * (wallSourceConst (3 / 4) + 1 / 4) / (11 / 16 - 3 / 8) ^ 2
  have hK₂ : 0 ≤ K₂ := by
    have := wallSourceConst_nonneg (3 / 4)
    positivity
  set K := wallSourceConst (3 / 4) + 4 * (wallSourceConst (3 / 4) + 1 / 4) / (11 / 16 - 3 / 8)
  have hK : 0 ≤ K := by norm_num [K, wallSourceConst]
  set Kg : ℝ := 8 * ((1 + (1 / 16) ^ 2) * (1 / 2)) / (1 / 16) ^ 2
  have hKg : 0 ≤ Kg := by positivity
  set l₂ := Real.log (1 + cp)
  have hl₂ : 0 ≤ l₂ := Real.log_nonneg (by linarith)
  refine ⟨Cw * (CL + CL * c₀ + Kg + CL * c₀ * l₂ + CL * c₀ + K₂ + K + 1), by positivity, ?_⟩
  intro f φ B hf hfR hB hφ x hx hx4 hx8
  have hF : Continuous (evenReflection f) :=
    continuous_evenReflection hf
  have hFe : ∀ y : ℝ^2, 0 ≤ y 1 → evenReflection f y = f y := fun _ hy ↦
    evenReflection_of_nonneg hy
  have hFB : ∀ y : ℝ^2, 0 ≤ y 1 → |evenReflection f y| ≤ B := fun y hy ↦ by
    rw [hFe y hy]; exact hB y hy
  have hφF := hφ.evenReflection
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  have hx1 : x 1 < 1 := by
    have := (le_abs_self (x 1)).trans (by simpa using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖)
    linarith
  -- the localized vorticity `g = χ₁ Ω†` and the potential source `p`
  set g : ℝ^2 → ℝ := fun y ↦ χ₁ y * weightedVorticity 1 (evenReflection f) y
  have hgc : Continuous g := continuous_cutoffVorticity hχ₁ hF
  have hgs : HasCompactSupport g := hasCompactSupport_cutoffVorticity hχ₁ _
  have hgR : ∀ y : ℝ^2, 0 ≤ y 1 → 1 / 16 < ‖y‖ → g y = 0 := fun y hy hyR ↦ by
    simp [g, weightedVorticity, hFe y hy, hfR y hy hyR]
  have hgB : ∀ y : ℝ^2, 0 ≤ y 1 → |g y| ≤ B := fun _ hy ↦ abs_cutoffVorticity_le hχ₁ hFB hy
  have hball : closedBall x (2 * (1 / 16)) ⊆ {y : ℝ^2 | 1 / 16 < ‖y‖} := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have := norm_sub_norm_le x y
    rw [norm_sub_rev] at this
    change 1 / 16 < ‖y‖
    linarith
  have hballL : closedBall x (2 * (1 / 16)) ⊆ closedBall (0 : ℝ^2) (1 / 2) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' y x
    linarith
  have hxR : x ∈ {y : ℝ^2 | 1 / 16 < ‖y‖} := hball (mem_closedBall_self (by norm_num))
  have hgd : DifferentiableAt ℝ (halfPlaneVelocity g) x := by
    have h0 : ∀ y ∈ HalfSpace.upper 2, 1 / 16 < ‖y‖ → g y = 0 := fun y hy hyR ↦
      hgR y (le_of_lt (show 0 < y 1 from hy)) hyR
    have hG : ContDiffAt ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) (halfSpaceGreenPotential g) x :=
      ((contDiffOn_halfSpaceGreenPotential_of_eq_zero_outside hgc hgs h0).contDiffAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hxR)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    exact (contDiffAt_planarStreamVelocity hG).differentiableAt one_ne_zero
  have hKg' : ‖fderivWithin ℝ (halfPlaneVelocity g) H̄ x‖ ≤ Kg * B := by
    rw [hgd.fderivWithin (uniqueDiffOn_closedUpper x hx)]
    have := norm_fderiv_halfPlaneVelocity_le_of_eq_zero_outside hgc hgs hgR (by norm_num) hgB
      (by norm_num : (0 : ℝ) < 1 / 16) hball hballL
    calc _ ≤ _ := this
      _ = Kg * B := by simp only [Kg]; ring
  -- the potential source
  have hpc : ContinuousOn (wallPotential χ₁ φ) H̄ :=
    (contDiff_wallPotential hχ₁ hφF.contDiff).continuous.continuousOn
  have hpR : ∀ y : ℝ^2, 0 ≤ y 1 → 3 / 4 < ‖y‖ → wallPotential χ₁ φ y = 0 :=
    fun _ _ hy ↦ wallPotential_eq_zero hχ₁ φ hy.le
  have hpH' := hpH hF hFB hφF
  have hdp := (hL.contDiffOn_one (by norm_num) (by norm_num) (by norm_num) hpc hpR
    hpH').differentiableOn one_ne_zero x hx
  have hKp := hL.norm_fderivWithin_le (by norm_num) (by norm_num) (by norm_num) hpc hpR hpH'
    (by positivity) (fun y hy ↦ abs_wallPotential_le hχ₁ hφF hFB hy) x hx
  have hcore := norm_fderiv_planarStreamVelocity_weightedStream_le hχ₁ hφF hF hFB
    (by norm_num : (3 / 8 : ℝ) < 11 / 16) hx hx8 hgd.differentiableWithinAt hdp
  have h3 := norm_planarStreamVelocity_weightedStream_le hχ₁ hφF hF hFB
    (by norm_num : (3 / 8 : ℝ) < 11 / 16) hx hx8
  have h4 := abs_weightedStream_le hφF hFB hx (by linarith)
  rw [((contDiffAt_rescaledVelocity hφ.contDiff hx1).differentiableAt one_ne_zero).fderivWithin
    (uniqueDiffOn_closedUpper x hx)]
  have h1 := hw hφ.contDiff x hx8
  set Lg := Real.log (2 + B)
  have hLg : 0 ≤ Lg := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 + cp * B) ≤ l₂ + Lg := PDE.Analysis.log_two_add_mul_le hcp hB0
  have hlogp : c₀ * B * Real.log (2 + cp * B) ≤ c₀ * B * (l₂ + Lg) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hp : ‖fderivWithin ℝ (halfPlaneVelocity (wallPotential χ₁ φ)) H̄ x‖ ≤
      CL * (1 + c₀ * B * (l₂ + Lg) + c₀ * B) := by
    refine hKp.trans ?_
    gcongr
  have hcore' : ‖fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) x‖ ≤
      Kg * B + CL * (1 + c₀ * B * (l₂ + Lg) + c₀ * B) + K₂ * B :=
    hcore.trans (add_le_add (add_le_add hKg' hp) le_rfl)
  have h3' : ‖planarStreamVelocity (weightedStream 1 φ) x‖ ≤ K * B := h3
  set Ctot := CL + CL * c₀ + Kg + CL * c₀ * l₂ + CL * c₀ + K₂ + K + 1
  have hBL : 0 ≤ B * Lg := mul_nonneg hB0 hLg
  have hc₁ : 0 ≤ CL * c₀ := mul_nonneg hCL hc₀
  have hc₂ : 0 ≤ CL * c₀ * l₂ := mul_nonneg hc₁ hl₂
  have e1 : CL ≤ Ctot := by simp only [Ctot]; linarith
  have e2 : CL * c₀ * (B * Lg) ≤ Ctot * (B * Lg) :=
    mul_le_mul_of_nonneg_right (by simp only [Ctot]; linarith) hBL
  have e3 : (CL * c₀ * l₂ + CL * c₀ + Kg + K₂ + K + 1) * B ≤ Ctot * B :=
    mul_le_mul_of_nonneg_right (by simp only [Ctot]; linarith) hB0
  have hS : ‖fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) x‖ +
      ‖planarStreamVelocity (weightedStream 1 φ) x‖ + |weightedStream 1 φ x| ≤
      Ctot * (1 + B * Lg + B) := by
    calc _ ≤ Kg * B + CL * (1 + c₀ * B * (l₂ + Lg) + c₀ * B) + K₂ * B + K * B + B / 4 :=
          add_le_add (add_le_add hcore' h3') h4
      _ = CL + CL * c₀ * (B * Lg) + (CL * c₀ * l₂ + CL * c₀ + Kg + K₂ + K + 1 / 4) * B := by
          ring
      _ ≤ CL + CL * c₀ * (B * Lg) + (CL * c₀ * l₂ + CL * c₀ + Kg + K₂ + K + 1) * B := by
          gcongr
          norm_num
      _ ≤ Ctot + Ctot * (B * Lg) + Ctot * B := by linarith
      _ = Ctot * (1 + B * Lg + B) := by ring
  calc _ ≤ _ := h1
    _ ≤ Cw * (Ctot * (1 + B * Lg + B)) := by gcongr
    _ = _ := by ring

end Euler.BoundaryBlowup
