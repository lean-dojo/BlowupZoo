/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.WellPosednessSolution
public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityExterior
public import PDE.Fluid.HalfPlaneSystem.VorticityBound
public import PDE.Fluid.HalfPlaneSystem.Continuation

/-!
# The continuation alternative near the wall

## Motivation

When does the solution of the Euler system near the wall stop? The interface asks: if the life
span `T` is finite, then either `∫₀ᵀ (sup |∇u| + sup |∇θ|)` is infinite, with the velocity
gradient measured only in the half-disc of radius `1/4`, or the supports reach the radius
`1/16`. The half-plane system gives this with the gradient of the velocity law on the whole
half-plane. Why are the two criteria the same? (step 1 of the Euler outline, the local theory
near the wall; question `bb-steps`)

## The idea

The continuation criterion of the half-plane system integrates the supremum over the closed
upper half-plane `H̄` of the derivative of the wall law; that of the physical system integrates
the supremum of the derivative of the velocity only over the half-disc of radius `1/4`. Outside
this half-disc the wall law is the cut-off velocity, whose derivative is bounded there by
`C (1 + B log (2 + B) + B)` with `B = sup |ω|`, since the vorticity is supported in the disc of
radius `1/16`. On `[0, T)` the vorticity is bounded by its data and the integral of the
temperature gradient (transport along the flow with the forcing `r⁻⁴ θ_x`). So for `T < ∞` the
two criteria are finite together, and the alternative of the half-plane system gives that of
the physical system.

## Main results

* `exists_iSup_fderivWithin_wallLaw_le`: the supremum over `H̄` of the derivative of the wall law
  is at most the supremum of the derivative of the velocity over the half-disc of radius `1/4`
  plus `C (1 + B log (2 + B) + B)`, for **all** data odd in `x`, continuous on `H̄`, supported in
  a disc of radius `R < 1/16` and bounded by `B`.
* `continuationIntegral_ne_top`: for **all** solutions of the half-plane system with the wall
  law on a finite life span whose vorticity is odd in `x`, a finite continuation integral of the
  physical system implies a finite one of the half-plane system.
* `wallContinuation`: the continuation alternative of the physical system from that of the
  half-plane system (the same solutions).
* `iSup_fderivWithin_le_iSup`: on `H̄` the derivative within `H̄` of a `C¹` function is at most the
  supremum of its derivative over the open upper half-plane (**all** `C¹` functions).

## Relations

The bound outside the half-disc is `exists_norm_fderivWithin_rescaledVelocity_le_exterior`
(`NearWallVelocityExterior.lean`) with the size bound `exists_norm_rescaledVelocity_le`
(`NearWallVelocitySize.lean`) and the cutoff of `WallLawVelocity.lean`. The law is the cut-off
velocity by `wallLaw_eq_cutVelocity` (`WallLaw.lean`). The bound of the vorticity is
`HalfPlaneSystem.IsSolutionOn.abs_vorticity_le_add_lintegral` (`VorticityBound.lean` in the
folder `PDE/Fluid/HalfPlaneSystem`), and the stream function of a solution is
`isRescaledStream_cellStream_of_isSolutionOn` (`WellPosednessSolution.lean`).

`WellPosedness.lean` uses `wallContinuation` for the last clause of `wallWellPosedness`.

## What stays open

The constant `C` is not computed. Nothing else in this module.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Metric MeasureTheory Boussinesq Boussinesq.BoundaryBlowup PDE.Common
open Boussinesq.HalfPlane (lifeSpan)
open scoped Topology NNReal ENNReal

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-- **The derivative of the wall law on `H̄`** is at most the supremum of the derivative of the
velocity over the half-disc of radius `1/4` plus `C (1 + B log (2 + B) + B)`, for data odd in `x`,
continuous on `H̄`, vanishing there outside a disc of radius `R < 1/16` and bounded by `B`. -/
theorem exists_iSup_fderivWithin_wallLaw_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {R B : ℝ}, ContinuousOn f H̄ → IsTangentiallyOdd f →
      R < 1 / 16 → (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → IsRescaledStream 1 f φ →
      (⨆ x ∈ H̄, ‖fderivWithin ℝ (wallLaw f) H̄ x‖ₑ) ≤
        (⨆ x ∈ upperHalfPlane ∩ ball (0 : ℝ^2) (1 / 4),
          ‖fderiv ℝ (rescaledVelocity 1 φ) x‖ₑ) +
          ENNReal.ofReal (C * (1 + B * Real.log (2 + B) + B)) := by
  obtain ⟨C₁, hC₁, hfar⟩ := exists_norm_fderivWithin_rescaledVelocity_le_exterior
  obtain ⟨Cv, hCv, hvel⟩ := exists_norm_rescaledVelocity_le
  obtain ⟨c, hc, hcut⟩ := exists_norm_fderiv_velocityCutoff_le
  refine ⟨C₁ + c * Cv, by positivity, ?_⟩
  intro f φ R B hf hodd hR hfR hB hφ
  refine iSup₂_le fun x hx ↦ ?_
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  have hL0 : 0 ≤ B * Real.log (2 + B) := mul_nonneg hB0 (Real.log_nonneg (by linarith))
  -- On `H̄` the wall law of an odd datum is the cut-off velocity of its cell stream.
  have hEq : EqOn (wallLaw f) (cutVelocity φ) H̄ := fun y hy ↦
    wallLaw_eq_cutVelocity hf hodd hR.le hfR hφ hy
  have heq : fderivWithin ℝ (wallLaw f) H̄ x = fderiv ℝ (cutVelocity φ) x := by
    rw [fderivWithin_congr hEq (hEq hx)]
    exact ((contDiff_cutVelocity hφ.contDiff).differentiable one_ne_zero x).fderivWithin
      (IncompressibleFlow.uniqueDiffOn_closedUpper x hx)
  rw [heq]
  -- Inside the disc of radius `1/4` the cutoff is one and the derivative is that of the
  -- velocity. Outside it the vorticity vanishes nearby and the exterior bound applies.
  by_cases hx4 : ‖x‖ < 1 / 4
  · have hev : cutVelocity φ =ᶠ[𝓝 x] rescaledVelocity 1 φ := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx4] with y hy
      simp [cutVelocity, velocityCutoff_eq_one hy.le]
    rw [hev.fderiv_eq]
    have hx1 : x 1 < 1 := apply_one_lt_one (by linarith)
    have hcont : ContinuousAt (fderiv ℝ (rescaledVelocity 1 φ)) x :=
      ((contDiffAt_rescaledVelocity hφ.contDiff hx1).fderiv_right (m := 0)
        (by norm_num)).continuousAt
    have hle := HalfPlaneSystem.enorm_le_iSup_of_continuousAt (U := ball (0 : ℝ^2) (1 / 4))
      (S := upperHalfPlane ∩ ball (0 : ℝ^2) (1 / 4)) isOpen_ball (fun z hz hz1 ↦ ⟨hz1, hz⟩)
      (mem_ball_zero_iff.mpr hx4) hx hcont
    exact le_add_right hle
  · refine le_add_left ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx5 : 5 / 16 < ‖x‖
    · rw [fderiv_cutVelocity_eq_zero φ hx5, norm_zero]
      positivity
    · have hx38 : ‖x‖ ≤ 3 / 8 := by linarith
      have hx1 : x 1 < 1 := apply_one_lt_one hx38
      have h1 := norm_fderiv_cutVelocity_le hφ.contDiff hcut hx hx1
      have h2 := hfar hf (fun y hy hy16 ↦ hfR y hy (by linarith)) hB hφ x hx (not_lt.mp hx4)
        hx38
      have h3 := hvel hf hB hφ x hx hx38
      calc _ ≤ C₁ * (1 + B * Real.log (2 + B) + B) + c * (Cv * B) := by
            refine h1.trans (add_le_add h2 ?_)
            exact mul_le_mul_of_nonneg_left h3 hc
        _ ≤ (C₁ + c * Cv) * (1 + B * Real.log (2 + B) + B) := by
            nlinarith [mul_nonneg hc hCv, mul_nonneg (mul_nonneg hc hCv) hL0]

/-- On `H̄` the derivative within `H̄` of a `C¹` function is at most the supremum of its derivative
over the open upper half-plane. -/
theorem iSup_fderivWithin_le_iSup {θ : ℝ^2 → ℝ} (hθ : ContDiff ℝ 1 θ) :
    (⨆ x ∈ H̄, ‖fderivWithin ℝ θ H̄ x‖ₑ) ≤ ⨆ x ∈ upperHalfPlane, ‖fderiv ℝ θ x‖ₑ := by
  refine iSup₂_le fun x hx ↦ ?_
  rw [(hθ.differentiable one_ne_zero x).fderivWithin
    (IncompressibleFlow.uniqueDiffOn_closedUpper x hx)]
  exact HalfPlaneSystem.enorm_le_iSup_of_continuousAt isOpen_univ (fun z _ hz ↦ hz) (mem_univ x)
    hx (hθ.continuous_fderiv one_ne_zero).continuousAt

variable {sol : HalfPlaneSystem.Fields} {T : ℝ≥0∞}

/-- **The two continuation criteria are finite together.** For a solution of the wall system on
`[0, T)`, `T < ∞`, odd in `x`, if the continuation integral of the physical system is finite, so is
that of the half-plane system. -/
theorem continuationIntegral_ne_top (hT : T ≠ ⊤)
    (h : HalfPlaneSystem.IsSolutionOn wallLaw wallCoefficient (1 / 16) sol
      (Boussinesq.HalfPlane.lifeSpan T))
    (hodd : ∀ t ∈ Boussinesq.HalfPlane.lifeSpan T, IsTangentiallyOdd fun x ↦ sol.vorticity x t)
    {N₀ : ℝ} (hN₀ : ∀ x : ℝ^2, 0 ≤ x 1 → |sol.vorticity x 0| ≤ N₀)
    (hW : wallContinuationIntegral (cellStreamFields sol) T ≠ ⊤) :
    HalfPlaneSystem.continuationIntegral wallLaw sol T ≠ ⊤ := by
  obtain ⟨C, -, hsup⟩ := exists_iSup_fderivWithin_wallLaw_le
  set V : ℝ → ℝ≥0∞ := fun t ↦ ⨆ x ∈ upperHalfPlane ∩ ball (0 : ℝ^2) (1 / 4),
    ‖fderiv ℝ (rescaledVelocity 1 (cellStream fun y ↦ sol.vorticity y t)) x‖ₑ
  set G : ℝ → ℝ≥0∞ := fun t ↦ ⨆ x ∈ upperHalfPlane, ‖fderiv ℝ (fun y ↦ sol.temperature y t) x‖ₑ
  have hW' : ∫⁻ t in Boussinesq.HalfPlane.lifeSpan T, V t + G t ≠ ⊤ := hW
  have hG : ∫⁻ t in Boussinesq.HalfPlane.lifeSpan T, G t ≠ ⊤ :=
    ne_top_of_le_ne_top hW' (lintegral_mono fun t ↦ le_add_self)
  set B := N₀ + wallCoefficientBound 0 * (∫⁻ t in Boussinesq.HalfPlane.lifeSpan T, G t).toReal
  have hB : ∀ t ∈ Boussinesq.HalfPlane.lifeSpan T, ∀ x : ℝ^2, 0 ≤ x 1 →
      |sol.vorticity x t| ≤ B := fun t ht x hx ↦
    h.abs_vorticity_le_add_lintegral isVelocityLaw_wall isForcingCoefficient_wallCoefficient hN₀
      (S := upperHalfPlane) (fun z hz ↦ hz) hG ht hx
  set F := C * (1 + B * Real.log (2 + B) + B)
  have hpt : ∀ t ∈ Boussinesq.HalfPlane.lifeSpan T,
      (⨆ x ∈ H̄, ‖fderivWithin ℝ (wallLaw fun y ↦ sol.vorticity y t) H̄ x‖ₑ) +
        (⨆ x ∈ H̄, ‖fderivWithin ℝ (fun y ↦ sol.temperature y t) H̄ x‖ₑ) ≤
        (V t + G t) + ENNReal.ofReal F := fun t ht ↦ by
    obtain ⟨R, hR, hz⟩ := exists_eq_zero_of_isSolutionOn h ht
    have h1 := hsup (h.contDiff_vorticity ht).continuous.continuousOn (hodd t ht) hR
      (fun y hy hyR ↦ (hz y hy hyR).1) (hB t ht)
      (isRescaledStream_cellStream_of_isSolutionOn h ht (hodd t ht))
    have h2 := iSup_fderivWithin_le_iSup (h.contDiff_temperature ht)
    calc _ ≤ (V t + ENNReal.ofReal F) + G t := add_le_add h1 h2
      _ = (V t + G t) + ENNReal.ofReal F := add_right_comm _ _ _
  have hvol := HalfPlaneSystem.volume_lifeSpan_ne_top hT
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' (Boussinesq.HalfPlane.measurableSet_lifeSpan T)
    hpt)
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  exact ENNReal.add_ne_top.mpr ⟨hW', ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol⟩

/-- **The continuation alternative of the physical system** from that of the half-plane
system: for a solution of the half-plane system with the wall law on `[0, T)`, `T < ∞`, with
vorticity odd in `x`, either the continuation integral of the physical system is infinite or no
radius below `1/16` contains the supports at all times.

It is the criterion that the bootstrap uses to make the solution global. Proof: if the supports
stay in a disc of radius below `1/16`, the alternative of the half-plane system makes its
continuation integral infinite, and the two integrals are finite together. -/
theorem wallContinuation
    (h : HalfPlaneSystem.IsSolutionOn wallLaw wallCoefficient (1 / 16) sol
      (Boussinesq.HalfPlane.lifeSpan T))
    (hodd : ∀ t ∈ Boussinesq.HalfPlane.lifeSpan T, IsTangentiallyOdd fun x ↦ sol.vorticity x t)
    {N₀ : ℝ} (hN₀ : ∀ x : ℝ^2, 0 ≤ x 1 → |sol.vorticity x 0| ≤ N₀)
    (hcont : T ≠ ⊤ → (∃ R' < (1 / 16 : ℝ), ∀ t ∈ Boussinesq.HalfPlane.lifeSpan T, ∀ x : ℝ^2,
      0 ≤ x 1 → R' < ‖x‖ → sol.vorticity x t = 0 ∧ sol.temperature x t = 0) →
      HalfPlaneSystem.continuationIntegral wallLaw sol T = ⊤) :
    T ≠ ⊤ → wallContinuationIntegral (cellStreamFields sol) T = ⊤ ∨
      ∀ ρ < (1 / 16 : ℝ), ∃ t ∈ lifeSpan T, ¬ IsWallSupportedAt (cellStreamFields sol) ρ t := by
  intro hT
  by_cases hall : ∀ ρ < (1 / 16 : ℝ), ∃ t ∈ lifeSpan T,
      ¬ IsWallSupportedAt (cellStreamFields sol) ρ t
  · exact Or.inr hall
  refine Or.inl ?_
  push Not at hall
  obtain ⟨ρ, hρ, hsupp⟩ := hall
  by_contra hW
  exact continuationIntegral_ne_top hT h hodd hN₀ hW (hcont hT ⟨ρ, hρ, fun t ht x hx hxρ ↦
    ⟨(hsupp t ht x hx hxρ.le).2, (hsupp t ht x hx hxρ.le).1⟩⟩)

end Euler.BoundaryBlowup
