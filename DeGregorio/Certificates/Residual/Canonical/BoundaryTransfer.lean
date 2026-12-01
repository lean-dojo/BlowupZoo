/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.CoarseBounds
public import DeGregorio.Certificates.Residual.Canonical.RightNormalization

/-!
# Residual transfer at the support boundary

Both profiles vanish at ten, and each velocity uses its own normalization
there. The profile and transport errors therefore retain a factor `10 - x`.
Keeping that factor through the residual expansion gives a uniform transfer
bound even after dividing by the vanishing boundary distance.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines CAS.Continuum RationalInterval
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- Shared endpoint values turn the first-jet error into a vanishing value error. -/
private theorem abs_panel_value_error_le_right (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel exactSlopes i).eval x -
      (profilePanel GlobalReplay.candidateSlopes i).eval x| ≤
        2 * GlobalReplay.slopeError * (10 - x) := by
  have hs := mem_support_of_mem_referencePanel i hx
  have h := (convex_Icc (0 : ℝ) 10).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ Approximation.contDiff_assembledError.differentiable_one y)
    (fun y hy ↦ show ‖deriv Approximation.assembledError y‖ ≤
        2 * GlobalReplay.slopeError by
      simpa only [Real.norm_eq_abs] using Approximation.abs_deriv_assembledError_le hy)
    (show (10 : ℝ) ∈ Icc (0 : ℝ) 10 by norm_num) hs
  have hzero : Approximation.assembledError 10 = 0 := by
    rw [← referenceMesh_endpoints.2]
    exact Approximation.assembledError_knot _
  simp only [hzero, sub_zero, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at h
  simpa only [Approximation.assembledError, Pi.sub_apply, profilePanel,
    HermiteData.assembledEvaluator_eq_piece _ _ i hx] using h

/-- The normalized candidate transport vanishes at ten, with derivative at most `201`. -/
private theorem abs_candidate_transport_le_right {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    |candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x| ≤
      201 * (10 - x) := by
  let b := fun y ↦ candidateNormalization * y +
    interpolatedVelocity GlobalReplay.candidateSlopes y
  have hb (y : ℝ) : HasDerivAt b
      (candidateNormalization + deriv (interpolatedVelocity GlobalReplay.candidateSlopes) y) y :=
    ((hasDerivAt_id y).const_mul candidateNormalization).add
      (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes y).differentiableAt.hasDerivAt
      |>.congr_deriv (by simp)
  have hzero : b 10 = 0 := by
    dsimp [b, candidateNormalization]
    ring
  have h := (convex_Icc (0 : ℝ) 10).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (hb y).differentiableAt)
    (fun y hy ↦ show ‖deriv b y‖ ≤ (201 : ℝ) by
      rw [(hb y).deriv, Real.norm_eq_abs]
      exact (abs_add_le _ _).trans
        ((add_le_add abs_candidateNormalization_le
          (abs_candidate_velocity_deriv_le hy)).trans (by norm_num)))
    (show (10 : ℝ) ∈ Icc (0 : ℝ) 10 by norm_num) hx
  simpa only [hzero, sub_zero, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub] using h

/-- The canonical residual transfer retains the distance to the right endpoint. -/
private theorem abs_canonicalPanelResidual_sub_candidate_le_right (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |canonicalPanelResidual i x - candidatePanelResidual i x| ≤
      (1 / 10 ^ 12) * (10 - x) := by
  let e := GlobalReplay.slopeError
  let d := 10 - x
  let a := Approximation.normalization exactSlopes +
    deriv (interpolatedVelocity exactSlopes) x
  let ac := candidateNormalization +
    deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x
  let b := Approximation.normalization exactSlopes * x + interpolatedVelocity exactSlopes x
  let bc := candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x
  let p := (profilePanel exactSlopes i).eval x
  let pc := (profilePanel GlobalReplay.candidateSlopes i).eval x
  let q := (profilePanel exactSlopes i).derivative.eval x
  let qc := (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x
  have hs := mem_support_of_mem_referencePanel i hx
  have he : 0 ≤ e := GlobalReplay.slopeError_pos.le
  have hd : 0 ≤ d := sub_nonneg.mpr hs.2
  have haerr : |a - ac| ≤ 6 * e := by
    have h := reactionErrorInterval_sound hs
    simpa only [reactionErrorInterval, symmetricErrorInterval, MemReal,
      Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat, slopeErrorQ_cast, ← abs_le] using h
  have hberr : |b - bc| ≤ 6 * e * d := by
    have h := Approximation.abs_transportError_le hs
    have heq : b - bc = Approximation.transportError x := by
      dsimp [b, bc, Approximation.transportError, Approximation.velocityError,
        Approximation.normalization, candidateNormalization]
      ring
    rw [heq]
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hperr : |p - pc| ≤ 2 * e * d := abs_panel_value_error_le_right i hx
  have hqerr : |q - qc| ≤ 2 * e := abs_panel_first_error_le i hx
  have hac : |ac| ≤ 201 :=
    (abs_add_le _ _).trans
      ((add_le_add abs_candidateNormalization_le
        (abs_candidate_velocity_deriv_le hs)).trans (by norm_num))
  have hbc : |bc| ≤ 201 * d := abs_candidate_transport_le_right hs
  have hpc : |pc| ≤ 2 * d :=
    (Convolution.abs_candidate_jet_le_endpoint i hx).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hd)
  have hqc : |qc| ≤ 2 :=
    (Convolution.abs_candidate_first_jet_le i hx).trans (by norm_num)
  have ha : |a| ≤ 201 + 6 * e := by
    have h := abs_add_le ac (a - ac)
    rw [add_sub_cancel] at h
    exact h.trans (add_le_add hac haerr)
  have hb : |b| ≤ (201 + 6 * e) * d := by
    have h := abs_add_le bc (b - bc)
    rw [add_sub_cancel] at h
    exact h.trans ((add_le_add hbc hberr).trans (by ring_nf; exact le_rfl))
  have hid : canonicalPanelResidual i x - candidatePanelResidual i x =
      (a - ac) * pc + a * (p - pc) - ((b - bc) * qc + b * (q - qc)) := by
    dsimp [canonicalPanelResidual, candidatePanelResidual, a, ac, b, bc, p, pc, q, qc]
    ring
  rw [hid]
  calc
    _ ≤ |a - ac| * |pc| + |a| * |p - pc| +
        (|b - bc| * |qc| + |b| * |q - qc|) := by
      exact (abs_sub _ _).trans (by
        simpa only [abs_mul] using add_le_add
          (abs_add_le ((a - ac) * pc) (a * (p - pc)))
          (abs_add_le ((b - bc) * qc) (b * (q - qc))))
    _ ≤ (6 * e) * (2 * d) + (201 + 6 * e) * (2 * e * d) +
        ((6 * e * d) * 2 + ((201 + 6 * e) * d) * (2 * e)) := by
      apply add_le_add
      · exact add_le_add (mul_le_mul haerr hpc (abs_nonneg _) (by positivity))
          (mul_le_mul ha hperr (abs_nonneg _) (by positivity))
      · exact add_le_add (mul_le_mul hberr hqc (abs_nonneg _) (by positivity))
          (mul_le_mul hb hqerr (abs_nonneg _) (by positivity))
    _ ≤ (1 / 10 ^ 12) * d := by
      have hconstant : 828 * e + 24 * e ^ 2 ≤ (1 / 10 ^ 12 : ℝ) := by
        norm_num [e, GlobalReplay.slopeError, GlobalReplay.residualBudget,
          GlobalReplay.denominator]
      nlinarith [mul_le_mul_of_nonneg_right hconstant hd]

/-- Dividing by the support distance preserves a uniform residual transfer bound. -/
theorem abs_canonicalRightNormalizedResidual_sub_candidate_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |canonicalRightNormalizedResidual x - candidatePanelResidual i x / (x - 10)| ≤
      1 / 10 ^ 12 := by
  have hleft : 0 ≤ referenceMesh.panelLeft i := by
    simpa only [StrictKnotMesh.panelLeft, referenceMesh_endpoints.1] using
      referenceMesh.strictMono_knot.monotone (Fin.zero_le i.castSucc)
  have hright : referenceMesh.panelRight i ≤ 10 := by
    simpa only [StrictKnotMesh.panelRight, referenceMesh_endpoints.2] using
      referenceMesh.strictMono_knot.monotone (Fin.le_last i.succ)
  have hx10 : x ∈ Ioo (0 : ℝ) 10 := ⟨hleft.trans_lt hx.1, hx.2.trans_le hright⟩
  have h := abs_canonicalPanelResidual_sub_candidate_le_right i ⟨hx.1.le, hx.2.le⟩
  rw [← canonicalResidual_eq_panel i hx, canonicalResidual_eq_rightNormalized hx10] at h
  have hne : x - 10 ≠ 0 := sub_ne_zero.mpr hx10.2.ne
  rw [← mul_div_cancel_left₀ (canonicalRightNormalizedResidual x) hne, ← sub_div,
    abs_div, abs_of_neg (sub_neg.mpr hx10.2), neg_sub]
  exact (div_le_iff₀ (sub_pos.mpr hx10.2)).mpr h

end DeGregorio.Certificates.Residual
