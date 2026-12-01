/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelError

/-!
# Integrating the quadratic model error

The normalized error is bounded by a constant times the distance from the
midpoint. Integrating its square retains the exact second moment of each panel.
The logarithmic endpoint panel is treated separately.
-/

@[expose] public noncomputable section

open MeasureTheory Set CAS.Splines CAS.Continuum
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The squared difference is integrable on each panel before the endpoint panel. -/
theorem intervalIntegrable_normalizedResidual_sub_model_sq
    (i : Fin 8000) (hi : i.val < 7999) :
    IntervalIntegrable (fun x ↦
      (candidateRightNormalizedResidual x - normalizedResidualModel i x) ^ 2)
      volume (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  have hab : referenceMesh.panelLeft i ≤ referenceMesh.panelRight i :=
    referenceMesh.strictMono_knot.monotone (Fin.castSucc_le_succ i)
  exact ContinuousOn.intervalIntegrable_of_Icc hab
    ((continuous_candidateRightNormalizedResidual.continuousOn.sub
      (continuousOn_normalizedResidualModel i hi)).pow 2)

/-- The squared model error contributes at most `M² h³/12` on an ordinary right panel. -/
theorem integral_normalizedResidual_sub_model_sq_le (i : Fin 8000)
    (hileft : 4000 ≤ i.val) (hiright : i.val < 7999) :
    (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      (candidateRightNormalizedResidual x - normalizedResidualModel i x) ^ 2) ≤
        (normalizedErrorSlope (7999 - i.val) : ℝ) ^ 2 / (12 * 800 ^ 3) := by
  have hwidth := referenceMesh_panel_width i
  have hab : referenceMesh.panelLeft i ≤ referenceMesh.panelRight i := by linarith
  have hm : (referenceMesh.panelLeft i + referenceMesh.panelRight i) / 2 =
      (referenceMidpointQ i : ℝ) := by
    simp only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      referenceMidpointQ, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_ofNat]
    cas
  have h := integral_sq_le_of_midpoint_bound
    (g := fun x ↦ candidateRightNormalizedResidual x - normalizedResidualModel i x)
    (A := 0) (B := (normalizedErrorSlope (7999 - i.val) : ℝ) ^ 2) (C := 0)
    hab (intervalIntegrable_normalizedResidual_sub_model_sq i hiright) (by
      intro x hx
      have he := pow_le_pow_left₀ (abs_nonneg _)
        (abs_normalizedResidual_sub_model_le i hileft hiright hx) 2
      simpa only [zero_mul, zero_add, add_zero, mul_pow, sq_abs, hm] using he)
  simp only [zero_mul, zero_add, add_zero, hwidth] at h
  exact h.trans_eq (by cas)

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
