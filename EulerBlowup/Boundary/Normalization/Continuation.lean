/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Normalization.Traces
public import PDE.Analysis.Calculus.NonvanishingInterval
public import PDE.Analysis.Calculus.ScaleBounds
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The continuation criterion of the normalized rescaled solution

## Motivation

The bootstrap controls the solution in the rescaled variables: the rates, the gradients and
the support. Why does such a control make the rescaled solution global? The continuation
criterion of the local theory is in physical variables, and the rescaling can also stop because
`ω_x(0)` vanishes. This module turns both into one criterion in rescaled variables (step 1 of
the Euler outline, the normalized dynamic rescaling equations, used in step 5; question
`bb-steps`).

## The idea

Let `P` be a solution of the physical system near the wall on `[0, T_p)` with the continuation
alternative of `WallWellPosedness`, and `J = (-δ, t_end)` the interval of nonvanishing of
`ω_x(0)`, maximal to the right (`t_end ≤ T_p`, and `ω_x(0, t_end) = 0` if `t_end < T_p`). If
the rescaled life span `σ₊ = sup τ(J ∩ [0, ∞))` is finite, then no single bound `M` controls,
at all rescaled times of `[0, σ₊)`, the rates `c_l`, `c_ω`, the rescaled velocity gradient on
the half-disk `|x| < 1/(4 C_l)`, the rescaled temperature gradient, together with one support
radius `ρ / C_l`, `ρ < 1/16`.

Indeed, bounded rates bound the scales above and below on `[0, σ₊)`
(`PDE.Analysis.exp_neg_mul_le_and_le_exp_mul`), so the physical time `t(σ) = ∫₀^σ C_ω` stays
below `σ₊ e^{M σ₊}`, and so does `t_end`, since the clock exhausts `J ∩ [0, ∞)`. If
`t_end < T_p`, the constant trace `C_ω C_l ω_x(0, t) = C₀ ω_x(0, 0)` keeps `|ω_x(0, t)|` above a
positive constant on `[0, t_end)`, against `ω_x(0, t_end) = 0`. If `t_end = T_p`, the support
bound gives the physical support radius `ρ` at every time, and the gradient bounds give a
uniform bound of the integrand of the continuation integral,
`|∇u(y)| = |∇ũ(y / C_l)| / C_ω` and `|∇θ(y)| = |∇θ̃(y / C_l)| / C_ω²`, so both branches of the
physical alternative fail.

## Main results

* `IsWallNormalizationSetting.not_forall_bounded`: the continuation criterion, for **all**
  normalization settings on an interval `(-δ, t_end)` that is maximal to the right, with the
  continuation alternative of the physical system and a temperature even in `x`, all initial
  scales `C₀ > 0`, all `M` and all `ρ < 1/16`.
* `IsWallNormalizationSetting.exists_physicalTime_eq`: every nonnegative time of `J` is the physical
  time of a nonnegative rescaled time (**all** settings).
* `IsWallNormalizationSetting.scales_le`, `IsWallNormalizationSetting.physicalTime_le`: rates
  bounded by `M` on `[0, σ]` give `e^{-M σ} ≤ C_ω ≤ e^{M σ}`,
  `C₀ e^{-M σ} ≤ C_l ≤ C₀ e^{M σ}` and `t(σ) ≤ σ e^{M σ}` (**all** settings and `σ`).
* `IsWallNormalizationSetting.isWallSupportedAt_of_wallRescaledSolution`,
  `IsWallNormalizationSetting.norm_fderiv_rescaledVelocity`,
  `IsWallNormalizationSetting.norm_fderiv_temperature`: supports and gradients scale back to the
  physical variables (**all** settings and nonnegative rescaled times).
* `IsRescaledStream.differentiableAt_rescaledVelocity`: the velocity of a stream of the cell at the
  scale one is differentiable where the radius does not vanish (**all** cell streams at the scale
  one).

## Relations

The setting `IsWallNormalizationSetting`, the rescaling `wallRescaling` and the scale laws
`IsWallNormalizationSetting.satisfiesDynamicRescalingLawsAt` are from `Rescaling.lean`. The
constant trace is `IsWallNormalizationSetting.traces_eq` (`Traces.lean`). The velocity of a
dilated stream is `rescaledVelocity_const_mul_comp_smul` (`Scaling.lean`).

`Existence.lean` uses `IsWallNormalizationSetting.not_forall_bounded` for the continuation
clause of `exists_isRescaledSolutionOn`. `Stability/GlobalExistence.lean` uses
`IsWallNormalizationSetting.scales_le`, and `Stability/GradientBound.lean` uses
`IsWallNormalizationSetting.norm_fderiv_rescaledVelocity` and
`IsRescaledStream.differentiableAt_rescaledVelocity`.

## What stays open

The criterion is a statement by contradiction: it gives no rate of growth. The bounds that
contradict it are the task of the bootstrap.
-/

@[expose] public noncomputable section

open PDE (contDiff_partialDeriv_of_succ)

namespace Euler.BoundaryBlowup

open Set Filter Metric MeasureTheory Boussinesq Boussinesq.BoundaryBlowup PDE.Common
  PDE.Analysis
open Boussinesq.HalfPlane (lifeSpan)
open scoped Topology ENNReal NNReal

set_option linter.missingDocs true

/-- The velocity of a stream function of the cell at the scale `1` is differentiable where the
radius does not vanish. -/
theorem IsRescaledStream.differentiableAt_rescaledVelocity {ω φ : ℝ^2 → ℝ}
    (h : IsRescaledStream 1 ω φ) {x : ℝ^2} (hx : radius 1 x ≠ 0) :
    DifferentiableAt ℝ (rescaledVelocity 1 φ) x := by
  rw [differentiableAt_piLp]
  intro i
  fin_cases i
  · exact h.differentiableAt_rescaledVelocity_zero hx
  · change DifferentiableAt ℝ (fun y ↦ rescaledVelocity 1 φ y 1) x
    have heq : (fun y ↦ rescaledVelocity 1 φ y 1) = fun y ↦ (∂[(0 : Fin 2)] φ) y := by
      funext y
      simp [rescaledVelocity]
    rw [heq]
    exact ((contDiff_partialDeriv_of_succ (m := 1) h.contDiff).differentiable one_ne_zero) x

/-! ### The clock and the scales -/

namespace IsWallNormalizationSetting

variable {P : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {T : ℝ≥0∞} {J : Set ℝ}
  (h : IsWallNormalizationSetting P v T J) {C₀ : ℝ} (hC₀ : 0 < C₀)
include h

/-- **The clock exhausts the nonnegative times of `J`**: every `t ∈ J`, `t ≥ 0`, is the physical
time of a nonnegative rescaled time. -/
theorem exists_physicalTime_eq {t : ℝ} (ht : t ∈ J) (ht0 : 0 ≤ t) (C₀ : ℝ) :
    ∃ σ ∈ wallRescaledTimes P J ∩ Ici 0, (wallRescaling P J C₀).physicalTime σ = t := by
  have hmono := DynamicRescalingData.strictMonoOn_rescaledClock h.isOpen h.ordConnected h.zero_mem
    h.continuousOn_wallVorticityRate
  refine ⟨DynamicRescalingData.rescaledClock (wallVorticityRate P) t, ⟨⟨t, ht, rfl⟩, ?_⟩, ?_⟩
  · have := hmono.monotoneOn h.zero_mem ht ht0
    rwa [DynamicRescalingData.rescaledClock_zero] at this
  · exact DynamicRescalingData.physicalTime_ofPhysicalRates_rescaledClock (a := wallSpatialRate P)
      h.isOpen h.ordConnected h.zero_mem h.continuousOn_wallVorticityRate ht

include hC₀

/-- **Bounds of the scales by bounded rates**: if `|c_l|, |c_ω| ≤ M` on `[0, σ]`, then
`e^{-M σ} ≤ C_ω(σ) ≤ e^{M σ}` and `C₀ e^{-M σ} ≤ C_l(σ) ≤ C₀ e^{M σ}`. Proof: the scale laws
`C_ω' = c_ω C_ω` and `C_l' = -c_l C_l` are linear equations with coefficients bounded by `M`,
with `C_ω(0) = 1` and `C_l(0) = C₀`. -/
theorem scales_le {σ M : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0)
    (hrates : ∀ s ∈ Icc 0 σ, |(wallRescaling P J C₀).spatialRate s| ≤ M ∧
      |(wallRescaling P J C₀).vorticityRate s| ≤ M) :
    Real.exp (-(M * σ)) ≤ (wallRescaling P J C₀).vorticityScale σ ∧
      (wallRescaling P J C₀).vorticityScale σ ≤ Real.exp (M * σ) ∧
      C₀ * Real.exp (-(M * σ)) ≤ (wallRescaling P J C₀).spatialScale σ ∧
      (wallRescaling P J C₀).spatialScale σ ≤ C₀ * Real.exp (M * σ) := by
  have hsub : Icc 0 σ ⊆ wallRescaledTimes P J := fun s hs ↦
    h.ordConnected_wallRescaledTimes.out h.zero_mem_wallRescaledTimes hσ.1 hs
  have hω := exp_neg_mul_le_and_le_exp_mul (f := (wallRescaling P J C₀).vorticityScale)
    (r := (wallRescaling P J C₀).vorticityRate) hσ.2
    (fun s hs ↦ (h.satisfiesDynamicRescalingLawsAt hC₀ (hsub hs)).vorticityScale_hasDerivAt)
    (fun s _ ↦ DynamicRescalingData.physicalVorticityScale_pos _ _) fun s hs ↦ (hrates s hs).2
  have hl := exp_neg_mul_le_and_le_exp_mul (f := (wallRescaling P J C₀).spatialScale)
    (r := fun s ↦ -(wallRescaling P J C₀).spatialRate s) hσ.2
    (fun s hs ↦ (h.satisfiesDynamicRescalingLawsAt hC₀ (hsub hs)).spatialScale_hasDerivAt)
    (fun s hs ↦ (h.satisfiesDynamicRescalingLawsAt hC₀ (hsub hs)).spatialScale_pos)
    fun s hs ↦ by rw [abs_neg]; exact (hrates s hs).1
  rw [h.vorticityScale_zero, one_mul, one_mul] at hω
  rw [h.spatialScale_zero] at hl
  exact ⟨hω.1, hω.2, hl.1, hl.2⟩

/-- **The physical time under bounded rates**: if `|c_l|, |c_ω| ≤ M` on `[0, σ]` with `M ≥ 0`,
then `t(σ) ≤ σ e^{M σ}`. -/
theorem physicalTime_le {σ M : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) (hM : 0 ≤ M)
    (hrates : ∀ s ∈ Icc 0 σ, |(wallRescaling P J C₀).spatialRate s| ≤ M ∧
      |(wallRescaling P J C₀).vorticityRate s| ≤ M) :
    (wallRescaling P J C₀).physicalTime σ ≤ σ * Real.exp (M * σ) := by
  have hsub : Icc 0 σ ⊆ wallRescaledTimes P J ∩ Ici 0 := fun s hs ↦
    ⟨h.ordConnected_wallRescaledTimes.out h.zero_mem_wallRescaledTimes hσ.1 hs, hs.1⟩
  have hd : ∀ s ∈ Icc 0 σ, HasDerivWithinAt (wallRescaling P J C₀).physicalTime
      ((wallRescaling P J C₀).vorticityScale s) (Icc 0 σ) s := fun s hs ↦
    (h.satisfiesDynamicRescalingLawsAt hC₀ (hsub hs).1).physicalTime_hasDerivAt.hasDerivWithinAt
  have hbd : ∀ s ∈ Ico 0 σ, ‖(wallRescaling P J C₀).vorticityScale s‖ ≤ Real.exp (M * σ) := by
    intro s hs
    have hsS := hsub (Ico_subset_Icc_self hs)
    have hs' := (h.scales_le hC₀ hsS fun r hr ↦ hrates r ⟨hr.1, hr.2.trans hs.2.le⟩).2.1
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < (wallRescaling P J C₀).vorticityScale s from
      DynamicRescalingData.physicalVorticityScale_pos _ _)]
    exact hs'.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2.le hM))
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd σ ⟨hσ.2, le_rfl⟩
  rw [h.physicalTime_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this
  linarith [le_abs_self ((wallRescaling P J C₀).physicalTime σ)]

/-! ### Scaling of the support and of the gradients -/

/-- **Supports scale back**: a support radius `ρ / C_l(σ)` of the rescaled solution at `σ` is the
support radius `ρ` of the physical solution at `t(σ)`. -/
theorem isWallSupportedAt_of_wallRescaledSolution {σ ρ : ℝ}
    (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0)
    (hs : IsWallSupportedAt (wallRescaledSolution P J C₀)
      (ρ / (wallRescaling P J C₀).spatialScale σ) σ) :
    IsWallSupportedAt P ρ ((wallRescaling P J C₀).physicalTime σ) := by
  intro y hy hρy
  have hlaws := h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1
  have hL := hlaws.spatialScale_pos
  have ht0 := h.physicalTime_nonneg (C₀ := C₀) hσ.1 hσ.2
  have hω : 0 < (wallRescaling P J C₀).vorticityScale σ :=
    DynamicRescalingData.physicalVorticityScale_pos _ _
  have hθ : (wallRescaling P J C₀).temperatureScale σ ≠ 0 := by
    intro h0
    have := hlaws.sourceScale_eq
    rw [h0, zero_mul] at this
    exact (pow_pos hω 2).ne' this.symm
  have hx1 : 0 ≤ (((wallRescaling P J C₀).spatialScale σ)⁻¹ • y) 1 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hL.le) hy
  have hxn : ρ / (wallRescaling P J C₀).spatialScale σ ≤
      ‖((wallRescaling P J C₀).spatialScale σ)⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hρy (inv_nonneg.2 hL.le)
  obtain ⟨h1, h2⟩ := hs _ hx1 hxn
  have hcy : (wallRescaling P J C₀).spatialScale σ •
      ((wallRescaling P J C₀).spatialScale σ)⁻¹ • y = y := by
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  rw [temperature_wallRescaledSolution, hcy, P.reflectTimeZero_temperature ht0] at h1
  rw [vorticity_wallRescaledSolution, hcy, P.reflectTimeZero_vorticity ht0] at h2
  exact ⟨(mul_eq_zero.1 h1).resolve_left hθ, (mul_eq_zero.1 h2).resolve_left hω.ne'⟩

/-- **The velocity gradient scales back**: `|∇ũ(y / C_l)| = C_ω |∇u(y)|` where the radius does
not vanish. Proof: the rescaled velocity is `(C_ω / C_l) u(C_l x)`, by the dilation of the
stream function of the cell, and the chain rule gives the factor `C_l`. -/
theorem norm_fderiv_rescaledVelocity {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0)
    {y : ℝ^2} (hy : radius 1 y ≠ 0) :
    ‖fderiv ℝ (rescaledVelocity ((wallRescaling P J C₀).spatialScale σ)
        (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ))
        (((wallRescaling P J C₀).spatialScale σ)⁻¹ • y)‖ =
      (wallRescaling P J C₀).vorticityScale σ *
        ‖fderiv ℝ (rescaledVelocity 1
          (fun q ↦ P.streamFunction q ((wallRescaling P J C₀).physicalTime σ))) y‖ := by
  set D := wallRescaling P J C₀
  set c := D.spatialScale σ
  set A := D.vorticityScale σ
  set φ := fun q ↦ P.streamFunction q (D.physicalTime σ) with hφdef
  have hc : 0 < c := (h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1).spatialScale_pos
  have hA : 0 < A := DynamicRescalingData.physicalVorticityScale_pos _ _
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  have hφ : ContDiff ℝ 2 φ := h.solution.regularity.streamFunction_spatial_contDiff ht
  have hcy : c • c⁻¹ • y = y := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hS : (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) =
      fun q ↦ A / c ^ 2 * φ (c • q) := rfl
  have hfun : rescaledVelocity c (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) =
      fun z ↦ (A / c) • rescaledVelocity 1 φ (c • z) := by
    rw [hS]
    funext z
    exact rescaledVelocity_const_mul_comp_smul (hφ.differentiable (by norm_num)) A hc.ne'
      (one_mul c) z
  have hu : DifferentiableAt ℝ (rescaledVelocity 1 φ) (c • c⁻¹ • y) := by
    rw [hcy]
    exact (h.solution.stream _ ht).differentiableAt_rescaledVelocity hy
  rw [hfun, fderiv_const_smul_comp_smul (A / c) c hu, hcy, norm_smul, Real.norm_eq_abs,
    div_mul_cancel₀ A hc.ne', abs_of_pos hA]

/-- **The temperature gradient scales back**: `|∇θ̃(y / C_l)| = C_ω² |∇θ(y)|`. -/
theorem norm_fderiv_temperature {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) (y : ℝ^2) :
    ‖fderiv ℝ (fun z ↦ (wallRescaledSolution P J C₀).temperature z σ)
        (((wallRescaling P J C₀).spatialScale σ)⁻¹ • y)‖ =
      (wallRescaling P J C₀).vorticityScale σ ^ 2 *
        ‖fderiv ℝ (fun z ↦ P.temperature z ((wallRescaling P J C₀).physicalTime σ)) y‖ := by
  set D := wallRescaling P J C₀
  set c := D.spatialScale σ
  have hlaws := h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1
  have hc : 0 < c := hlaws.spatialScale_pos
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  set g := fun z ↦ P.temperature z (D.physicalTime σ) with hg
  have hcy : c • c⁻¹ • y = y := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hfun : (fun z ↦ (wallRescaledSolution P J C₀).temperature z σ) =
      fun z ↦ D.temperatureScale σ • g (c • z) := by
    funext z
    rw [temperature_wallRescaledSolution, P.reflectTimeZero_temperature ht.1, smul_eq_mul]
  have hgd : DifferentiableAt ℝ g (c • c⁻¹ • y) :=
    ((h.solution.regularity.temperature_spatial_contDiff ht).differentiable one_ne_zero) _
  have hpos : 0 < D.temperatureScale σ * c := by
    rw [hlaws.sourceScale_eq]
    exact pow_pos (DynamicRescalingData.physicalVorticityScale_pos _ _) 2
  rw [hfun, fderiv_const_smul_comp_smul _ c hgd, hcy, norm_smul, Real.norm_eq_abs,
    abs_of_pos hpos, hlaws.sourceScale_eq]

/-! ### The continuation criterion -/

omit h hC₀ in
/-- **The continuation criterion of the normalized rescaled solution.** Let `P` be a solution of
the physical system with the normalization setting on `J = (-δ, t_end)`, `t_end ≤ T_p`, with
`ω_x(0, t_end) = 0` if `t_end < T_p`, with the continuation alternative of `WallWellPosedness`, and
with a temperature even in `x`. If the rescaled life span `sup τ(J ∩ [0, ∞))` is finite, then for
every `M` and every `ρ < 1/16` it is not true that at every rescaled time `σ ≥ 0` of `τ(J)` the
rates satisfy `|c_l|, |c_ω| ≤ M`, the rescaled velocity gradient is at most `M` on the half-disk
`|x| < 1/(4 C_l)` of the open upper half-plane, the rescaled temperature gradient is at most `M` on
the open upper half-plane, and the rescaled fields vanish outside the radius `ρ / C_l`.

It matters because the bootstrap gives exactly such bounds, so the rescaled life span is
infinite. Proof: bounded rates keep the scales between two positive constants and the physical
time bounded, so `t_end` is finite. If `t_end < T_p`, the constant trace keeps `|ω_x(0, t)|`
away from zero, against its vanishing at `t_end`. If `t_end = T_p`, the bounds scale back to a
bounded integrand of the continuation integral and to a fixed support radius, against the
continuation alternative. -/
theorem not_forall_bounded {δ : ℝ} {tEnd : ℝ≥0∞}
    (h : IsWallNormalizationSetting P v T (timeInterval (-δ) tEnd)) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (heven : ∀ t ∈ lifeSpan T, IsTangentiallyEven (fun x ↦ P.temperature x t))
    (htEndT : tEnd ≤ T) (hend : tEnd < T → vorticityXAtOrigin P tEnd.toReal = 0)
    (hcont : T ≠ ⊤ → wallContinuationIntegral P T = ⊤ ∨
      ∀ ρ < (1 / 16 : ℝ), ∃ t ∈ lifeSpan T, ¬ IsWallSupportedAt P ρ t)
    (hfin : (⨆ σ ∈ wallRescaledTimes P (timeInterval (-δ) tEnd) ∩ Ici 0,
      ENNReal.ofReal σ) ≠ ⊤)
    (M ρ : ℝ) (hρ : ρ < 1 / 16) :
    ¬ ∀ σ ∈ wallRescaledTimes P (timeInterval (-δ) tEnd) ∩ Ici 0,
      |(wallRescaling P (timeInterval (-δ) tEnd) C₀).spatialRate σ| ≤ M ∧
      |(wallRescaling P (timeInterval (-δ) tEnd) C₀).vorticityRate σ| ≤ M ∧
      (∀ x ∈ upperHalfPlane ∩ ball (0 : ℝ^2)
          (1 / (4 * (wallRescaling P (timeInterval (-δ) tEnd) C₀).spatialScale σ)),
        ‖fderiv ℝ (rescaledVelocity ((wallRescaling P (timeInterval (-δ) tEnd) C₀).spatialScale σ)
          (fun q ↦ (wallRescaledSolution P (timeInterval (-δ) tEnd) C₀).streamFunction q σ))
          x‖ ≤ M) ∧
      (∀ x ∈ upperHalfPlane,
        ‖fderiv ℝ (fun y ↦ (wallRescaledSolution P (timeInterval (-δ) tEnd) C₀).temperature y σ)
          x‖ ≤ M) ∧
      IsWallSupportedAt (wallRescaledSolution P (timeInterval (-δ) tEnd) C₀)
        (ρ / (wallRescaling P (timeInterval (-δ) tEnd) C₀).spatialScale σ) σ := by
  intro hb
  set J := timeInterval (-δ) tEnd with hJ
  set D := wallRescaling P J C₀ with hD
  set Sg := wallRescaledTimes P J ∩ Ici 0 with hSg
  set K := (⨆ σ ∈ Sg, ENNReal.ofReal σ).toReal with hK
  have h0 : (0 : ℝ) ∈ Sg := ⟨h.zero_mem_wallRescaledTimes, le_rfl⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0 h0).1
  have hδ : -δ < 0 := h.zero_mem.1
  have hσK : ∀ σ ∈ Sg, σ ≤ K := fun σ hσ ↦
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 (le_iSup₂_of_le σ hσ le_rfl)
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  set E := Real.exp (M * K) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hrates : ∀ σ ∈ Sg, ∀ s ∈ Icc 0 σ, |D.spatialRate s| ≤ M ∧ |D.vorticityRate s| ≤ M :=
    fun σ hσ s hs ↦ by
      have hs' : s ∈ Sg :=
        ⟨h.ordConnected_wallRescaledTimes.out h.zero_mem_wallRescaledTimes hσ.1 hs, hs.1⟩
      exact ⟨(hb s hs').1, (hb s hs').2.1⟩
  -- the scales on the whole life span
  have hscale : ∀ σ ∈ Sg, E⁻¹ ≤ D.vorticityScale σ ∧ D.vorticityScale σ ≤ E ∧
      D.spatialScale σ ≤ C₀ * E := by
    intro σ hσ
    obtain ⟨h1, h2, -, h4⟩ := h.scales_le hC₀ hσ (hrates σ hσ)
    have hMσ : M * σ ≤ M * K := mul_le_mul_of_nonneg_left (hσK σ hσ) hM
    refine ⟨?_, h2.trans (Real.exp_le_exp.2 hMσ),
      h4.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hMσ) hC₀.le)⟩
    rw [hE, ← Real.exp_neg]
    exact (Real.exp_le_exp.2 (neg_le_neg hMσ)).trans h1
  have hclock : ∀ σ ∈ Sg, D.physicalTime σ ≤ K * E := by
    intro σ hσ
    refine (h.physicalTime_le hC₀ hσ hM (hrates σ hσ)).trans ?_
    exact mul_le_mul (hσK σ hσ) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hσK σ hσ) hM))
      (Real.exp_pos _).le hK0
  -- the end of the interval is finite
  have htEnd : tEnd ≤ ENNReal.ofReal (K * E) := by
    by_contra hlt
    obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
    obtain ⟨σ, hσ, hσt⟩ := h.exists_physicalTime_eq ⟨hδ.trans_le hr0, hr2⟩ hr0 C₀
    have := hclock σ hσ
    rw [hσt] at this
    exact absurd ((ENNReal.ofReal_lt_ofReal_iff'.1 hr1).1) (not_lt.2 this)
  have htop : tEnd ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htEnd
  have htEnd0 : 0 < tEnd := by simpa using h.zero_mem.2
  rcases lt_or_eq_of_le htEndT with hlt | heq
  · -- the trace stays away from zero on `[0, t_end)`
    set te := tEnd.toReal with hte_def
    have hte : ENNReal.ofReal te = tEnd := ENNReal.ofReal_toReal htop
    have hte0 : 0 < te := ENNReal.toReal_pos htEnd0.ne' htop
    have hwte := hend hlt
    have hteT : te ∈ lifeSpan T := ⟨hte0.le, by rw [hte]; exact hlt⟩
    have hw0 : vorticityXAtOrigin P 0 ≠ 0 := by
      simpa using h.trace_ne_zero 0 h.zero_mem
    set c := |vorticityXAtOrigin P 0| / (E * E) with hc_def
    have hc : 0 < c := div_pos (abs_pos.2 hw0) (by positivity)
    have hlow : ∀ t ∈ Ico 0 te, c ≤ |vorticityXAtOrigin P t| := by
      intro t ht
      have htJ : t ∈ J := ⟨hδ.trans_le ht.1, by
        rw [← hte]
        exact (ENNReal.ofReal_lt_ofReal_iff hte0).2 ht.2⟩
      obtain ⟨σ, hσ, hσt⟩ := h.exists_physicalTime_eq htJ ht.1 C₀
      have htr := (h.traces_eq hC₀ heven hσ).1
      obtain ⟨a1, -, -⟩ := h.traces_wallRescaledSolution hC₀ hσ
      obtain ⟨b1, -, -⟩ := h.traces_wallRescaledSolution hC₀ h0
      rw [a1, b1, h.vorticityScale_zero, h.spatialScale_zero, h.physicalTime_zero, hσt,
        one_mul] at htr
      obtain ⟨-, hω2, hl2⟩ := hscale σ hσ
      have hωp : 0 < D.vorticityScale σ := DynamicRescalingData.physicalVorticityScale_pos _ _
      have hlp : 0 < D.spatialScale σ :=
        (h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1).spatialScale_pos
      have habs : |vorticityXAtOrigin P t| * (D.vorticityScale σ * D.spatialScale σ) =
          C₀ * |vorticityXAtOrigin P 0| := by
        have := congrArg abs htr
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hωp, abs_of_pos hlp, abs_of_pos hC₀] at this
        linarith
      have hprod : D.vorticityScale σ * D.spatialScale σ ≤ E * (C₀ * E) :=
        mul_le_mul hω2 hl2 hlp.le hEpos.le
      have h3 : C₀ * |vorticityXAtOrigin P 0| ≤ C₀ * (|vorticityXAtOrigin P t| * (E * E)) := by
        rw [← habs]
        nlinarith [abs_nonneg (vorticityXAtOrigin P t)]
      rw [hc_def, div_le_iff₀ (by positivity)]
      exact le_of_mul_le_mul_left h3 hC₀
    have hcw : ContinuousWithinAt (fun t ↦ |vorticityXAtOrigin P t|) (Ico 0 te) te :=
      continuous_abs.continuousAt.comp_continuousWithinAt
        ((h.continuousOn_vorticityXAtOrigin te hteT).mono (Ico_subset_lifeSpan hteT))
    have hne : (𝓝[Ico 0 te] te).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ico hte0.ne]
      exact ⟨hte0.le, le_rfl⟩)
    have hge : c ≤ |vorticityXAtOrigin P te| :=
      ge_of_tendsto hcw (eventually_nhdsWithin_of_forall hlow)
    rw [hwte, abs_zero] at hge
    linarith
  · -- `t_end = T_p`: both branches of the physical alternative fail
    have hT : T ≠ ⊤ := heq ▸ htop
    have hmemJ : ∀ t ∈ lifeSpan T, t ∈ J := fun t ht ↦
      ⟨hδ.trans_le ht.1, by rw [heq]; exact ht.2⟩
    rcases hcont hT with hint | hsupp
    · set B : ℝ≥0∞ := ENNReal.ofReal (M * E) + ENNReal.ofReal (M * (E * E)) with hB
      have hbound : ∀ t ∈ lifeSpan T,
          (⨆ x ∈ upperHalfPlane ∩ ball (0 : ℝ^2) (1 / 4),
            ‖fderiv ℝ (rescaledVelocity 1 (fun q ↦ P.streamFunction q t)) x‖ₑ) +
          (⨆ x ∈ upperHalfPlane, ‖fderiv ℝ (fun y ↦ P.temperature y t) x‖ₑ) ≤ B := by
        intro t ht
        obtain ⟨σ, hσ, hσt⟩ := h.exists_physicalTime_eq (hmemJ t ht) ht.1 C₀
        subst hσt
        obtain ⟨hω1, -, -⟩ := hscale σ hσ
        have hωp : 0 < D.vorticityScale σ := DynamicRescalingData.physicalVorticityScale_pos _ _
        have hlp : 0 < D.spatialScale σ :=
          (h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1).spatialScale_pos
        have hinv : (D.vorticityScale σ)⁻¹ ≤ E := (inv_le_comm₀ hωp hEpos).2 hω1
        have hx1 {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
            (D.spatialScale σ)⁻¹ • y ∈ upperHalfPlane := by
          change 0 < ((D.spatialScale σ)⁻¹ • y) 1
          simp only [PiLp.smul_apply, smul_eq_mul]
          exact mul_pos (inv_pos.2 hlp) hy
        refine add_le_add (iSup₂_le fun y hy ↦ ?_) (iSup₂_le fun y hy ↦ ?_)
        · rw [← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          have hyn : ‖y‖ < 1 / 4 := by simpa using hy.2
          have hr : radius 1 y ≠ 0 := by
            have h1 : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le (p := 2) y 1
            simp only [radius, one_mul]
            have := (le_abs_self (y 1)).trans h1
            linarith
          have hx : (D.spatialScale σ)⁻¹ • y ∈
              upperHalfPlane ∩ ball (0 : ℝ^2) (1 / (4 * D.spatialScale σ)) := by
            refine ⟨hx1 hy.1, ?_⟩
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hlp)]
            rw [show 1 / (4 * D.spatialScale σ) = (D.spatialScale σ)⁻¹ * (1 / 4) by
              field_simp]
            exact mul_lt_mul_of_pos_left hyn (inv_pos.2 hlp)
          have hgr := (hb σ hσ).2.2.1 _ hx
          rw [h.norm_fderiv_rescaledVelocity hC₀ hσ hr] at hgr
          have hle : ‖fderiv ℝ (rescaledVelocity 1
              (fun q ↦ P.streamFunction q (D.physicalTime σ))) y‖ ≤
              M * (D.vorticityScale σ)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hωp, mul_comm]
            exact hgr
          exact hle.trans (mul_le_mul_of_nonneg_left hinv hM)
        · rw [← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          have hgr := (hb σ hσ).2.2.2.1 _ (hx1 hy)
          rw [h.norm_fderiv_temperature hC₀ hσ y] at hgr
          have hle : ‖fderiv ℝ (fun z ↦ P.temperature z (D.physicalTime σ)) y‖ ≤
              M * ((D.vorticityScale σ)⁻¹ * (D.vorticityScale σ)⁻¹) := by
            rw [← mul_inv, ← sq, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hωp 2), mul_comm]
            exact hgr
          exact hle.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul hinv hinv (inv_pos.2 hωp).le hEpos.le) hM)
      have hsub : lifeSpan T ⊆ Icc 0 T.toReal := fun t ht ↦
        ⟨ht.1, (ENNReal.ofReal_le_iff_le_toReal hT).1 ht.2.le⟩
      have hlt : wallContinuationIntegral P T < ⊤ := by
        calc wallContinuationIntegral P T ≤ ∫⁻ _ in lifeSpan T, B :=
              setLIntegral_mono measurable_const hbound
          _ = B * volume (lifeSpan T) := setLIntegral_const _ _
          _ ≤ B * volume (Icc (0 : ℝ) T.toReal) := by gcongr
          _ < ⊤ := by
            rw [Real.volume_Icc]
            exact ENNReal.mul_lt_top (by simp [hB]) ENNReal.ofReal_lt_top
      exact absurd hint hlt.ne
    · obtain ⟨t, ht, hns⟩ := hsupp ρ hρ
      obtain ⟨σ, hσ, hσt⟩ := h.exists_physicalTime_eq (hmemJ t ht) ht.1 C₀
      apply hns
      rw [← hσt]
      exact h.isWallSupportedAt_of_wallRescaledSolution hC₀ hσ (hb σ hσ).2.2.2.2

end IsWallNormalizationSetting

end Euler.BoundaryBlowup
