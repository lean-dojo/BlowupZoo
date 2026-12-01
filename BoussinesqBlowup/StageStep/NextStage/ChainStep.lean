/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.Kit.Bootstrap
import BoussinesqBlowup.StageStep.NextStage.LeverBudget
import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget.AngleFan
import BoussinesqBlowup.TowerEstimates.OlderLayers.Angles
import BoussinesqBlowup.TowerEstimates.OlderLayers.PropagatorBound
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.StageStep.NextStage.ChainStep.ClosedHalf

/-!
# The open half of the bootstrap step and the child records

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `child_records_aux_deform_aux_dev`: A covector with a forced dual transport deviates from the
  transported one by at most `B C |u - v|`.
* `child_records_aux_deform_aux_twin`: Every nonzero covector at `v` extends to a nonvanishing
  covector transported by the dual flow.
* `child_records_aux_deform_aux_annih`: A gradient within `ε` of the shear `Ω ξ̂ ⊗ ξ̂^⊥` moves `ξ`
  by at most `ε ‖ξ‖` under its adjoint.
* `child_records_aux_deform_aux_e01`: `e^0.01 ≤ 1.0101`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- A covector with a forced dual transport deviates from the transported one by at most
`B C |u - v|`. -/
theorem child_records_aux_deform_aux_dev (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator A (Icc t0 t1) Φ)
    (ξ g : ℝ → R2) (hξ : ∀ t ∈ Icc t0 t1,
      HasDerivWithinAt ξ (-(ContinuousLinearMap.adjoint (A t)) (ξ t) + g t) (Icc t0 t1) t)
    (B C : ℝ) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hB : ∀ r ∈ Icc t0 t1, ∀ u ∈ Icc t0 t1, ‖Φ r u‖ ≤ B)
    (hC : ∀ r ∈ Icc t0 t1, ‖g r‖ ≤ C) :
    ∀ v ∈ Icc t0 t1, ∀ u ∈ Icc t0 t1, ‖ξ u - ContinuousLinearMap.adjoint (Φ v u) (ξ v)‖ ≤
      B * C * |u - v| := by
  intro v hv u hu
  set J := Icc t0 t1
  set δ : R2 := ξ u - ContinuousLinearMap.adjoint (Φ v u) (ξ v) with hδ
  have hpair : ∀ x : R2, |inner ℝ (ξ u) x - inner ℝ (ξ v) (Φ v u x)| ≤ B * C * ‖x‖ * |u - v| := by
    intro x
    have hΦx : ∀ r ∈ J, HasDerivWithinAt (fun r ↦ Φ r u x) ((A r) (Φ r u x)) J r := by
      intro r hr
      have h1 := (hΦ.eqn u hu r hr).clm_apply (hasDerivWithinAt_const r J x)
      simpa using h1
    have hf : ∀ r ∈ J, HasDerivWithinAt (fun r ↦ inner ℝ (ξ r) (Φ r u x))
        (inner ℝ (g r) (Φ r u x)) J r := by
      intro r hr
      have h := (hξ r hr).inner ℝ (hΦx r hr)
      refine h.congr_deriv ?_
      rw [inner_add_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
      ring
    have hbound : ∀ r ∈ J, ‖inner ℝ (g r) (Φ r u x)‖ ≤ B * C * ‖x‖ := by
      intro r hr
      calc ‖inner ℝ (g r) (Φ r u x)‖ ≤ ‖g r‖ * ‖Φ r u x‖ := norm_inner_le_norm _ _
        _ ≤ C * (B * ‖x‖) := mul_le_mul (hC r hr) ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hB r hr u hu) (norm_nonneg _))) (norm_nonneg _) hC0
        _ = B * C * ‖x‖ := by ring
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbound (convex_Icc t0 t1) hv hu
    rw [hΦ.init u hu] at h
    simp only [ContinuousLinearMap.coe_id', id_eq, Real.norm_eq_abs] at h
    calc |inner ℝ (ξ u) x - inner ℝ (ξ v) (Φ v u x)| ≤ B * C * ‖x‖ * ‖u - v‖ := h
      _ = B * C * ‖x‖ * |u - v| := by rw [Real.norm_eq_abs]
  have hδx : inner ℝ δ δ = inner ℝ (ξ u) δ - inner ℝ (ξ v) (Φ v u δ) := by
    rw [hδ, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  have h1 : ‖δ‖ ^ 2 ≤ B * C * ‖δ‖ * |u - v| := by
    rw [← real_inner_self_eq_norm_sq, hδx]
    exact (le_abs_self _).trans (hpair δ)
  by_cases h0 : ‖δ‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖δ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Every nonzero covector at `v` extends to a nonvanishing covector transported by the dual flow.
-/
theorem child_records_aux_deform_aux_twin (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (hA : ContinuousOn A (Icc t0 t1))
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator A (Icc t0 t1) Φ) (v : ℝ) (hv : v ∈ Icc t0 t1)
    (ζ₀ : R2) (h0 : ζ₀ ≠ 0) :
    ∃ ζ : ℝ → R2, IsDualTransported A (Icc t0 t1) ζ ∧ ζ v = ζ₀ ∧
      (∀ w ∈ Icc t0 t1, ∀ u ∈ Icc t0 t1, ζ u = ContinuousLinearMap.adjoint (Φ w u) (ζ w)) ∧
      ∀ u ∈ Icc t0 t1, ζ u ≠ 0 := by
  have hAc : ContinuousOn (fun t ↦ -(ContinuousLinearMap.adjoint (A t))) (Icc t0 t1) := by fun_prop
  obtain ⟨Ψ, hΨ⟩ := linPropagator_exists (fun t ↦ -(ContinuousLinearMap.adjoint (A t))) t0 t1 hAc
  refine ⟨fun u ↦ Ψ u v ζ₀, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have h := (hΨ.eqn v hv u hu).clm_apply (hasDerivWithinAt_const u (Icc t0 t1) ζ₀)
    simpa using h
  · change Ψ v v ζ₀ = ζ₀; rw [hΨ.init v hv]; rfl
  · have hdual : ∀ t ∈ Icc t0 t1, HasDerivWithinAt (fun u ↦ Ψ u v ζ₀)
        (-(ContinuousLinearMap.adjoint (A t)) ((fun u ↦ Ψ u v ζ₀) t) + (fun _ ↦ (0 : R2)) t)
          (Icc t0 t1) t := by
      intro t ht
      have h := (hΨ.eqn v hv t ht).clm_apply (hasDerivWithinAt_const t (Icc t0 t1) ζ₀)
      simpa using h
    obtain ⟨B, hB⟩ : ∃ B, ∀ r ∈ Icc t0 t1, ∀ u ∈ Icc t0 t1, ‖Φ r u‖ ≤ B := by
      have hjc := linPropagator_jointly_continuous A t0 t1 hA Φ hΦ
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hjc
      exact ⟨B, fun r hr u hu ↦ hB (r, u) ⟨hr, hu⟩⟩
    intro w hw u hu
    have h := child_records_aux_deform_aux_dev A t0 t1 Φ hΦ (fun u ↦ Ψ u v ζ₀) (fun _ ↦ 0) hdual
      (max B 0) 0 (le_max_right _ _) le_rfl (fun r hr u hu ↦ (hB r hr u hu).trans (le_max_left _ _))
      (fun r _ ↦ by simp) w hw u hu
    simp only [mul_zero, zero_mul] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  · intro u hu hzero
    have hdual : ∀ t ∈ Icc t0 t1, HasDerivWithinAt (fun u ↦ Ψ u v ζ₀)
        (-(ContinuousLinearMap.adjoint (A t)) ((fun u ↦ Ψ u v ζ₀) t) + (fun _ ↦ (0 : R2)) t)
          (Icc t0 t1) t := by
      intro t ht
      have h := (hΨ.eqn v hv t ht).clm_apply (hasDerivWithinAt_const t (Icc t0 t1) ζ₀)
      simpa using h
    obtain ⟨B, hB⟩ : ∃ B, ∀ r ∈ Icc t0 t1, ∀ u ∈ Icc t0 t1, ‖Φ r u‖ ≤ B := by
      have hjc := linPropagator_jointly_continuous A t0 t1 hA Φ hΦ
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hjc
      exact ⟨B, fun r hr u hu ↦ hB (r, u) ⟨hr, hu⟩⟩
    have h := child_records_aux_deform_aux_dev A t0 t1 Φ hΦ (fun u ↦ Ψ u v ζ₀) (fun _ ↦ 0) hdual
      (max B 0) 0 (le_max_right _ _) le_rfl (fun r hr u hu ↦ (hB r hr u hu).trans (le_max_left _ _))
      (fun r _ ↦ by simp) u hu v hv
    simp only [mul_zero, zero_mul] at h
    have hrep : Ψ v v ζ₀ = ContinuousLinearMap.adjoint (Φ u v) (Ψ u v ζ₀) :=
      sub_eq_zero.1 (norm_le_zero_iff.1 h)
    rw [hΨ.init v hv] at hrep
    apply h0
    have : (Ψ u v) ζ₀ = 0 := hzero
    simpa [this] using hrep

/-- A gradient within `ε` of the shear `Ω ξ̂ ⊗ ξ̂^⊥` moves `ξ` by at most `ε ‖ξ‖` under its adjoint.
-/
theorem child_records_aux_deform_aux_annih (Nf : R2 →L[ℝ] R2) (Ω ε : ℝ) (ξ : R2)
    (hE : ‖Nf - Ω • ContinuousLinearMap.smulRight (innerSL ℝ (unitVec ξ)) (perp (unitVec ξ))‖ ≤ ε) :
    ‖ContinuousLinearMap.adjoint Nf ξ‖ ≤ ε * ‖ξ‖ := by
  set P : R2 →L[ℝ] R2 := ContinuousLinearMap.smulRight (innerSL ℝ (unitVec ξ))
      (perp (unitVec ξ)) with hP
  have hPadj : ContinuousLinearMap.adjoint (Ω • P) ξ = 0 := by
    apply ext_inner_right ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, smul_apply,
      real_inner_smul_right, hP, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_smul_right,
      frame2D_facts_aux_perp_unitVec, real_inner_smul_right, frame2D_facts_aux_inner_self_perp]
    ring
  have hsplit : ContinuousLinearMap.adjoint Nf ξ = ContinuousLinearMap.adjoint (Nf - Ω • P) ξ := by
    rw [map_sub, sub_apply, hPadj, sub_zero]
  rw [hsplit]
  calc ‖ContinuousLinearMap.adjoint (Nf - Ω • P) ξ‖ ≤
        ‖ContinuousLinearMap.adjoint (Nf - Ω • P)‖ * ‖ξ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖Nf - Ω • P‖ * ‖ξ‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ε * ‖ξ‖ := mul_le_mul_of_nonneg_right hE (norm_nonneg _)

/-- `e^0.01 ≤ 1.0101`. -/
theorem child_records_aux_deform_aux_e01 : Real.exp 0.01 ≤ 1.0101 := by cega

end Tower
end BoussinesqBlowup
