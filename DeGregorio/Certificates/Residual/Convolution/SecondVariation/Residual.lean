/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.SecondVariation.Curvature
public import DeGregorio.Certificates.Residual.Convolution.SecondVariation.Third

/-!
# A global cell modulus for the second residual derivative

The polynomial third jet is charged through its square mass, and the endpoint
logarithm is retained as an integrable function. The interior jump logarithms
remain separate from this regular part and already have a global square bound.
-/

@[expose] public noncomputable section

open Set DeGregorio.Profiles
open CAS.Continuum RationalInterval
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (abs_sub_referenceMidpoint_le)

namespace DeGregorio.Certificates.Residual.Convolution

/-- The regular second residual derivative has a uniform cell modulus with explicit
support singularities, including on the final cell. -/
theorem abs_regularResidualSecond_sub_midpoint_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |regularResidualSecond i x - regularResidualSecond i (referenceMidpointQ i)| ≤
      1 / 80 + 6 * |(candidateCenteredCoefficients 3 i 0 : ℝ)| *
        |x - (referenceMidpointQ i : ℝ)| +
      (1 / 4) * |Real.log (10 - x) - Real.log (10 - (referenceMidpointQ i : ℝ))| +
      (1 / 2) * |x - (referenceMidpointQ i : ℝ)| /
        (10 - (referenceMidpointQ i : ℝ)) := by
  let m : ℝ := referenceMidpointQ i
  let p := (profilePanel GlobalReplay.candidateSlopes i).eval
  let d := (profilePanel GlobalReplay.candidateSlopes i).derivative.eval
  let q := (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval
  let t : ℝ := candidateCenteredCoefficients 3 i 0
  let v := deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes))
  let a (y : ℝ) := candidateNormalization +
    deriv (interpolatedVelocity GlobalReplay.candidateSlopes) y
  let b (y : ℝ) := candidateNormalization * y +
    interpolatedVelocity GlobalReplay.candidateSlopes y
  let l : ℝ := |Real.log (10 - x) - Real.log (10 - m)|
  let z : ℝ := |x - m| / (10 - m)
  have hxc : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) :=
    ⟨hx.1.le, hx.2.le⟩
  have hm := referenceMidpoint_mem_panel i
  have hcheck := RemainderBounds.remainder_checked i
  have hc := hcheck
  simp only [remainderCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hthird : |regularVelocityThird x * p x - regularVelocityThird m * p m| ≤
      1 / 200 + 1 / 2 * z := by
    simpa only [z, mul_div_assoc] using abs_regularVelocityThird_mul_profile_sub_le i hx
  have hcurv : |v x * d x - v m * d m| ≤ 7 / 2000 + 1 / 4 * l :=
    abs_curvature_mul_first_jet_sub_le i hx
  have ha : |a x - a m| ≤ 3 / 500 := by
    simp only [a, add_sub_add_left_eq_sub]
    exact abs_candidate_velocity_deriv_sub_le
      (mem_support_of_mem_referencePanel i hxc)
      (mem_support_of_mem_referencePanel i ⟨hm.1.le, hm.2.le⟩)
      (abs_sub_referenceMidpoint_le i hxc)
  have hq : |q x| ≤ 13 / 25 := abs_candidate_second_jet_le_of_checked i hc.1 hxc
  have ham : |a m| ≤ 29 / 10 :=
    (abs_le_absMax (midpointReaction_sound i)).trans (by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hc.2.1)
  have haq : |q x * (a x - a m)| ≤ 39 / 12500 := by
    rw [abs_mul]
    have h := mul_le_mul hq ha (abs_nonneg _) (by norm_num)
    linarith
  have hqd : q x - q m = t * (x - m) := candidate_second_jet_sub i x m
  have hadq : |a m * (q x - q m)| ≤ (29 / 10) * |t| * |x - m| := by
    rw [hqd, abs_mul, abs_mul]
    have h := mul_le_mul_of_nonneg_right ham
      (mul_nonneg (abs_nonneg t) (abs_nonneg (x - m)))
    nlinarith
  have haall : |a x * q x - a m * q m| ≤
      39 / 12500 + (29 / 10) * |t| * |x - m| := by
    rw [show a x * q x - a m * q m =
      q x * (a x - a m) + a m * (q x - q m) by cas]
    exact (abs_add_le _ _).trans (add_le_add haq hadq)
  have hb : |b x - b m| ≤ 3 * |x - m| :=
    abs_candidate_transport_sub_le i hcheck hxc ⟨hm.1.le, hm.2.le⟩
  have hbt : |b x * t - b m * t| ≤ 3 * |t| * |x - m| := by
    rw [← sub_mul, abs_mul]
    have h := mul_le_mul_of_nonneg_right hb (abs_nonneg t)
    nlinarith
  have he (y : ℝ) : regularResidualSecond i y =
      regularVelocityThird y * p y + v y * d y - a y * q y - b y * t := by
    unfold regularResidualSecond
    rw [ThirdSource.third_jet_eval]
  rw [he x, he m]
  have heq : (regularVelocityThird x * p x + v x * d x - a x * q x - b x * t) -
      (regularVelocityThird m * p m + v m * d m - a m * q m - b m * t) =
      ((regularVelocityThird x * p x - regularVelocityThird m * p m) +
        (v x * d x - v m * d m)) -
        ((a x * q x - a m * q m) + (b x * t - b m * t)) := by cas
  rw [heq]
  have ht := (abs_sub
    ((regularVelocityThird x * p x - regularVelocityThird m * p m) + (v x * d x - v m * d m))
    ((a x * q x - a m * q m) + (b x * t - b m * t))).trans
    (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  change _ ≤ 1 / 80 + 6 * |t| * |x - m| + 1 / 4 * l + 1 / 2 * |x - m| / (10 - m)
  rw [mul_div_assoc]
  change _ ≤ 1 / 80 + 6 * |t| * |x - m| + 1 / 4 * l + 1 / 2 * z
  nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg (x - m))]

end DeGregorio.Certificates.Residual.Convolution
