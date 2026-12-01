/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Endpoint.Parameters
public import PDE.Analysis.Calculus.Deriv.LogEndpointRemainder

/-!
# Candidate velocity after removing the endpoint logarithm

The regular curvature variation and the nonsingular support logarithm leave
an error at most `13/5000`. Integrating from ten gives linear and quadratic
errors for the reaction and transport respectively, without differentiating
the curvature or assuming a finite curvature value at ten.
-/

@[expose] public noncomputable section

open Set PDE.Analysis DeGregorio.Profiles
open CAS.Analysis
open DeGregorio.Certificates.Residual.Convolution
open DeGregorio.Stability.Nonlocal.Canonical.Curvature

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral.Endpoint

local notation "uc" => interpolatedVelocity GlobalReplay.candidateSlopes

/-- The rational endpoint collar is exactly the final open mesh panel. -/
theorem mem_last_panel {x : ℝ} (hx : x ∈ Ioo (7999 / 800 : ℝ) 10) :
    x ∈ Ioo (referenceMesh.panelLeft (Fin.last 7999))
      (referenceMesh.panelRight (Fin.last 7999)) := by
  rw [← panelLeftQ_cast, ← panelRightQ_cast]
  norm_num [panelLeftQ, panelRightQ]
  exact hx

/-- The singular logarithm accounts for the entire unbounded part of the final curvature. -/
private theorem abs_curvature_sub_model_le {x : ℝ} (hx : x ∈ Ioo (7999 / 800 : ℝ) 10) :
    |deriv (deriv uc) x - (curvatureConstant -
      logCoefficient * Real.log (10 - x))| ≤ 13 / 5000 := by
  have hxp := mem_last_panel hx
  have hm := Convolution.referenceMidpoint_mem_panel (Fin.last 7999)
  have hxm : |x - (15999 / 1600 : ℝ)| ≤ 1 / 1600 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hsum := abs_candidate_curvature_log_sub_le sharpSource_checked
    (x := x) (m := 15999 / 1600) (by constructor <;> linarith [hx.1, hx.2])
    (by norm_num) hxm
  have hplus := abs_log_sub_log_le (a := x + 10) (b := 15999 / 1600 + 10)
    (ε := 15999 / 800) (by norm_num) (by linarith [hx.1]) (by norm_num)
  simp only [add_sub_add_right_eq_sub] at hplus
  have hp : |Real.log (x + 10) - Real.log (15999 / 1600 + 10)| ≤ 1 / 31998 := by
    linarith
  have he :
      deriv (deriv uc) x - (curvatureConstant - logCoefficient * Real.log (10 - x)) =
        (candidateCurvatureLogSum x - candidateCurvatureLogSum (15999 / 1600)) /
          Real.pi +
        logCoefficient * (Real.log (x + 10) - Real.log (15999 / 1600 + 10)) := by
    have he := candidateCurvature_eq (referenceMidpointQ (Fin.last 7999))
      (referencePanel_ne_knot _ hm) (neg_referencePanel_ne_knot _ hm)
    norm_num only [referenceMidpointQ, Fin.val_last, Rat.cast_div, Rat.cast_add,
      Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] at he
    unfold curvatureConstant logCoefficient
    rw [candidateCurvature_eq x (referencePanel_ne_knot _ hxp)
      (neg_referencePanel_ne_knot _ hxp), he, Real.log_neg_eq_log,
      show x - 10 = -(10 - x) by cas, Real.log_neg_eq_log]
    norm_num only at ⊢
    cas using Real.pi_pos
  rw [he]
  have hs := div_le_div_of_nonneg_right hsum Real.pi_pos.le
  have ha : |logCoefficient| ≤ 21119 / 100000 := by
    rw [abs_of_nonneg (by linarith [logCoefficient_mem.1])]
    exact logCoefficient_mem.2
  have hb := mul_le_mul ha hp (abs_nonneg _) (by norm_num)
  have ht := abs_add_le
    ((candidateCurvatureLogSum x - candidateCurvatureLogSum (15999 / 1600)) / Real.pi)
    (logCoefficient * (Real.log (x + 10) - Real.log (15999 / 1600 + 10)))
  rw [abs_div, abs_of_pos Real.pi_pos, abs_mul] at ht
  have hn : (13 / 1600 : ℝ) / Real.pi + (21119 / 100000) * (1 / 31998) ≤
      13 / 5000 := by
    have hpi : Real.pi ∈ Icc (314 / 100 : ℝ) (315 / 100) := by
      constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2]
    generalize Real.pi = p at *
    cega
  linarith

private theorem hasDerivAt_reaction {x : ℝ}
    (hx : x ∈ Ioo (7999 / 800 : ℝ) 10) :
    HasDerivAt (fun y ↦ candidateNormalization + deriv uc y) (deriv (deriv uc) x) x := by
  have he : deriv uc = hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) :=
    funext fun y ↦ (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes y).deriv
  have hd : DifferentiableAt ℝ (deriv uc) x := by
    rw [he]
    exact (hasDerivAt_hilbertPV_interpolatedProfile GlobalReplay.candidateSlopes x
      (referencePanel_ne_knot _ (mem_last_panel hx))
      (neg_referencePanel_ne_knot _ (mem_last_panel hx))).differentiableAt
  exact hd.hasDerivAt.const_add candidateNormalization

/-- The reaction differs from the logarithmic model by a linearly vanishing error. -/
theorem abs_reaction_sub_model_le {x : ℝ} (hx : x ∈ Ioo (7999 / 800 : ℝ) 10) :
    |candidateNormalization + deriv uc x -
      rightLogSlope 10 reaction curvatureConstant logCoefficient x| ≤
        (13 / 5000) * (10 - x) := by
  apply abs_sub_rightLogSlope_le hx.2.le
    (continuous_const.add
      (contDiff_one_interpolatedVelocity GlobalReplay.candidateSlopes).continuous_deriv_one
      |>.continuousOn) rfl
  · intro y hy
    exact hasDerivAt_reaction ⟨hx.1.trans hy.1, hy.2⟩
  · intro y hy
    exact abs_curvature_sub_model_le ⟨hx.1.trans hy.1, hy.2⟩

/-- Integrating the reaction error gives the factor `1/2` for the transport. -/
theorem abs_transport_sub_model_le {x : ℝ} (hx : x ∈ Ioo (7999 / 800 : ℝ) 10) :
    |candidateNormalization * x + uc x -
      rightLogPrimitive 10 reaction curvatureConstant logCoefficient x| ≤
        (13 / 10000) * (10 - x) ^ 2 := by
  rw [show (13 / 10000 : ℝ) = (13 / 5000) / 2 by norm_num]
  apply abs_sub_rightLogPrimitive_le
    (u := fun y ↦ candidateNormalization * y + uc y)
    (u' := fun y ↦ candidateNormalization + deriv uc y) (E := 13 / 5000) hx.2.le
    (((continuous_const.mul continuous_id).add
      (contDiff_one_interpolatedVelocity GlobalReplay.candidateSlopes).continuous).continuousOn)
  · unfold candidateNormalization
    cas
  · intro y _
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id y).const_mul candidateNormalization).fun_add
        ((contDiff_one_interpolatedVelocity GlobalReplay.candidateSlopes).differentiable_one y
          |>.hasDerivAt)
  · intro y hy
    exact abs_reaction_sub_model_le ⟨hx.1.trans hy.1, hy.2⟩

end DeGregorio.Certificates.Residual.RightNormalizedIntegral.Endpoint
