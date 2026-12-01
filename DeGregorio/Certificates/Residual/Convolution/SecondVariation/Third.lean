/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Convolution.SecondVariation.Support
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Range
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Variation

/-!
# Variation of the profile times the third velocity jet

The source logarithms use their checked correlation with the profile. The
support rational term keeps a midpoint denominator; its square sum is finite
even on the final panel.
-/

@[expose] public noncomputable section

open Set DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (abs_sub_referenceMidpoint_le)

namespace DeGregorio.Certificates.Residual.Convolution

/-- The regular third-velocity contribution has a finite midpoint-distance modulus. -/
theorem abs_regularVelocityThird_mul_profile_sub_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |regularVelocityThird x * (profilePanel GlobalReplay.candidateSlopes i).eval x -
      regularVelocityThird (referenceMidpointQ i) *
        (profilePanel GlobalReplay.candidateSlopes i).eval (referenceMidpointQ i : ℝ)| ≤
      1 / 200 + (1 / 2) * |x - (referenceMidpointQ i : ℝ)| /
        (10 - (referenceMidpointQ i : ℝ)) := by
  let p := (profilePanel GlobalReplay.candidateSlopes i).eval
  let m : ℝ := referenceMidpointQ i
  let s := velocityThirdSource GlobalReplay.candidateSlopes
  let e (y : ℝ) := evenKnotLog y 10
  let q : ℝ := candidateEndpointSecondQ
  let a : ℝ := GlobalReplay.candidateSlopes (Fin.last 8000)
  let z : ℝ := |x - m| / (10 - m)
  have hxc : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) :=
    ⟨hx.1.le, hx.2.le⟩
  have hm := referenceMidpoint_mem_panel i
  have hxs := mem_support_of_mem_referencePanel i hxc
  have hms := mem_support_of_mem_referencePanel i ⟨hm.1.le, hm.2.le⟩
  have hdist : (1 / 1600 : ℝ) ≤ 10 - m := half_cell_le_ten_sub_referenceMidpoint i
  have hz : 0 ≤ z := div_nonneg (abs_nonneg _) (by linarith)
  have hd : |p x - p m| ≤ 501 / 800000 := by
    have h := abs_candidate_jet_sub_le i hxc ⟨hm.1.le, hm.2.le⟩
    have hd := abs_sub_referenceMidpoint_le i hxc
    dsimp only [p, m]
    linarith
  have hs : |p x * (s x - s m)| ≤ 47 / 4000 := by
    have h := ThirdSource.abs_profile_mul_thirdSource_sub_le hxs hms
      (abs_sub_referenceMidpoint_le i hxc)
    rw [interpolatedProfile_eq_panel GlobalReplay.candidateSlopes i hxc] at h
    exact h
  have hsm : |s m| ≤ 2 := ThirdSource.abs_thirdSource_midpoint_le i
  have hsprod : |s m * (p x - p m)| ≤ 501 / 400000 := by
    rw [abs_mul]
    have h := mul_le_mul hsm hd (abs_nonneg _) (by norm_num)
    linarith
  have hsall : |p x * (s x - s m) + s m * (p x - p m)| ≤ 5201 / 400000 :=
    (abs_add_le _ _).trans (by linarith)
  have he : |p x * (e x - e m)| ≤ 2907 / 1600000 := by
    rw [abs_mul]
    exact abs_candidate_jet_mul_evenLog_sub_le i hx
  have hem : |e m| ≤ 11 := abs_evenKnotLog_midpoint_le i
  have heprod : |e m * (p x - p m)| ≤ 5511 / 800000 := by
    rw [abs_mul]
    have h := mul_le_mul hem hd (abs_nonneg _) (by norm_num)
    linarith
  have heall : |p x * (e x - e m) + e m * (p x - p m)| ≤ 13929 / 1600000 :=
    (abs_add_le _ _).trans (by linarith)
  have hq : |q| ≤ 1 / 5 := (abs_candidateEndpointSecondQ_le).trans (by norm_num)
  have hqprod : |q * (p x * (e x - e m) + e m * (p x - p m))| ≤
      13929 / 8000000 := by
    rw [abs_mul]
    have h := mul_le_mul hq heall (abs_nonneg _) (by norm_num)
    linarith
  have hplus : |p x / (x + 10) - p m / (m + 10)| ≤ 3 / 32000 := by
    have h := abs_candidate_reflected_support_quotient_sub_le i hxc
    have hd := abs_sub_referenceMidpoint_le i hxc
    dsimp only [p, m]
    linarith
  have hminus : |p x / (x - 10) - p m / (m - 10)| ≤ 501 / 250 * z := by
    have h := abs_candidate_support_quotient_sub_le i hx
    simpa only [z, mul_div_assoc] using h
  have ha : |a| ≤ 2 / 3 := abs_candidate_endpoint_slope_le.trans (by norm_num)
  have hall : |(p x / (x + 10) - p m / (m + 10)) -
      (p x / (x - 10) - p m / (m - 10))| ≤ 3 / 32000 + 501 / 250 * z :=
    (abs_sub _ _).trans (add_le_add hplus hminus)
  have haprod : |a * ((p x / (x + 10) - p m / (m + 10)) -
      (p x / (x - 10) - p m / (m - 10)))| ≤ 1 / 16000 + 167 / 125 * z := by
    rw [abs_mul]
    have h := mul_le_mul ha hall (abs_nonneg _) (by norm_num)
    nlinarith
  have heq : regularVelocityThird x * p x - regularVelocityThird m * p m =
      ((p x * (s x - s m) + s m * (p x - p m)) -
        q * (p x * (e x - e m) + e m * (p x - p m)) +
        a * ((p x / (x + 10) - p m / (m + 10)) -
          (p x / (x - 10) - p m / (m - 10)))) / Real.pi := by
    unfold regularVelocityThird
    dsimp only [s, e, q, a]
    cas using Real.pi_ne_zero
  change |regularVelocityThird x * p x - regularVelocityThird m * p m| ≤ _
  rw [heq, abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  have ht := (abs_add_le
    ((p x * (s x - s m) + s m * (p x - p m)) -
      q * (p x * (e x - e m) + e m * (p x - p m)))
    (a * ((p x / (x + 10) - p m / (m + 10)) -
      (p x / (x - 10) - p m / (m - 10))))).trans
    (add_le_add (abs_sub _ _) le_rfl)
  have hπ : 314 / 100 < Real.pi := by linarith [Real.pi_gt_d2]
  have hπz := mul_le_mul_of_nonneg_right hπ.le hz
  change _ ≤ (1 / 200 + 1 / 2 * |x - m| / (10 - m)) * Real.pi
  rw [mul_div_assoc]
  change _ ≤ (1 / 200 + 1 / 2 * z) * Real.pi
  nlinarith

end DeGregorio.Certificates.Residual.Convolution
