/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Convolution.SecondVariation.Residual
public import DeGregorio.Certificates.Residual.Canonical.DerivativeEnergyTransfer

/-!
# Integrable second-derivative remainders on every panel

The regular modulus and the small curvature-jump logarithms give one square
majorant. Its endpoint logarithm is integrated, including on the final panel.
This also supplies the L² domain required by the affine midpoint estimate.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set CAS.Splines DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution

/-- The square majorant keeps the third jet, support logarithm, and jump terms separate. -/
def secondDerivativeRemainderMajorant (i : Fin 8000) (x : ℝ) : ℝ :=
  (101 / 100) *
    (1 / 3200 +
      216 * (candidateCenteredCoefficients 3 i 0 : ℝ) ^ 2 *
        (x - (referenceMidpointQ i : ℝ)) ^ 2 +
      (3 / 8) *
        (Real.log (10 - x) - Real.log (10 - (referenceMidpointQ i : ℝ))) ^ 2 +
      (3 / 2) * ((x - (referenceMidpointQ i : ℝ)) /
        (10 - (referenceMidpointQ i : ℝ))) ^ 2) +
    404 * candidateThirdBoundaryError x ^ 2

/-- Young's inequality separates the already certified jump logarithms from the regular part. -/
private theorem second_deriv_sub_midpoint_sq_le_majorant (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (deriv (deriv (candidatePanelResidual i)) x -
      regularResidualSecond i (referenceMidpointQ i)) ^ 2 ≤
        secondDerivativeRemainderMajorant i x := by
  let m : ℝ := referenceMidpointQ i
  let t : ℝ := candidateCenteredCoefficients 3 i 0
  let l : ℝ := Real.log (10 - x) - Real.log (10 - m)
  let z : ℝ := (x - m) / (10 - m)
  have hm : 0 < 10 - m := by
    have h := half_cell_le_ten_sub_referenceMidpoint i
    dsimp only [m]
    linarith
  have hreg := abs_regularResidualSecond_sub_midpoint_le i hx
  have hz : |z| = |x - m| / (10 - m) := by
    dsimp only [z]
    rw [abs_div, abs_of_pos hm]
  have hr : |regularResidualSecond i x - regularResidualSecond i m| ≤
      1 / 80 + 6 * |t| * |x - m| + (1 / 4) * |l| + (1 / 2) * |z| := by
    rw [hz]
    simpa only [m, t, l, mul_div_assoc] using hreg
  have hcs (a b c d : ℝ) :
      (a + b + c + d) ^ 2 ≤ 2 * a ^ 2 + 6 * b ^ 2 + 6 * c ^ 2 + 6 * d ^ 2 := by
    nlinarith [sq_nonneg (a - b - c - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  have hrs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hr
  rw [sq_abs] at hrs
  have hrbound :
      (regularResidualSecond i x - regularResidualSecond i m) ^ 2 ≤
        1 / 3200 + 216 * t ^ 2 * (x - m) ^ 2 + (3 / 8) * l ^ 2 +
          (3 / 2) * z ^ 2 := by
    have h := hrs.trans (hcs (1 / 80) (6 * |t| * |x - m|) ((1 / 4) * |l|)
      ((1 / 2) * |z|))
    simp only [mul_pow, sq_abs] at h
    nlinarith only [h]
  have hcheck := RemainderBounds.remainder_checked i
  simp only [remainderCheck, Bool.and_eq_true] at hcheck
  have hp := abs_candidate_jet_le_of_checked i hcheck.1 ⟨hx.1.le, hx.2.le⟩
  have hquot : |(profilePanel GlobalReplay.candidateSlopes i).eval x / Real.pi| ≤ 2 := by
    rw [abs_div, abs_of_pos Real.pi_pos]
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_gt_three]
  have hj :
      |candidateThirdBoundaryError x / Real.pi *
        (profilePanel GlobalReplay.candidateSlopes i).eval x| ≤
          2 * |candidateThirdBoundaryError x| := by
    rw [show candidateThirdBoundaryError x / Real.pi *
      (profilePanel GlobalReplay.candidateSlopes i).eval x =
        candidateThirdBoundaryError x *
          ((profilePanel GlobalReplay.candidateSlopes i).eval x / Real.pi) by cas,
      abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hquot (abs_nonneg (candidateThirdBoundaryError x))]
  have hjs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hj
  simp only [sq_abs, mul_pow] at hjs
  have hy := two_mul_le_add_mul_sq
    (a := regularResidualSecond i x - regularResidualSecond i m)
    (b := candidateThirdBoundaryError x / Real.pi *
      (profilePanel GlobalReplay.candidateSlopes i).eval x)
    (by norm_num : (0 : ℝ) < 1 / 100)
  norm_num at hy
  rw [deriv_candidatePanelResidual_second_eq i hx]
  change _ ≤ (101 / 100) *
    (1 / 3200 + 216 * t ^ 2 * (x - m) ^ 2 + (3 / 8) * l ^ 2 + (3 / 2) * z ^ 2) +
      404 * candidateThirdBoundaryError x ^ 2
  nlinarith only [hrbound, hjs, hy]

/-- The support logarithm remains square integrable even on the final panel. -/
private theorem intervalIntegrable_secondDerivativeRemainderMajorant (i : Fin 8000) :
    IntervalIntegrable (secondDerivativeRemainderMajorant i) volume
      (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  have hab : referenceMesh.panelLeft i ≤ referenceMesh.panelRight i :=
    referenceMesh.strictMono_knot.monotone (Fin.castSucc_le_succ i)
  have hlog : MemLp (fun x ↦
      Real.log (10 - x) - Real.log (10 - (referenceMidpointQ i : ℝ))) 2
      (volume.restrict (Ioc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))) := by
    have he (x : ℝ) : Real.log (10 - x) = Real.log (x - 10) := by
      rw [← neg_sub, Real.log_neg_eq_log]
    simp_rw [he]
    exact (memLp_log_sub hab 10).sub (memLp_const _)
  have hj := memLp_candidateThirdBoundaryError.mono_measure
    (Measure.restrict_mono (show Ioc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) ⊆
        Ioc (0 : ℝ) 10 from by
      intro x hx
      have hs := mem_support_of_mem_referencePanel i ⟨hx.1.le, hx.2⟩
      exact ⟨lt_of_le_of_lt (by
        change (0 : ℝ) ≤ (i.val : ℝ) / 800
        positivity) hx.1, hs.2⟩) le_rfl)
  have hlI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hlog.integrable_sq
  have hjI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hj.integrable_sq
  have hpI : IntervalIntegrable (fun x ↦
      (1 / 3200 : ℝ) + 216 * (candidateCenteredCoefficients 3 i 0 : ℝ) ^ 2 *
        (x - (referenceMidpointQ i : ℝ)) ^ 2) volume
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hzI : IntervalIntegrable (fun x ↦
      ((x - (referenceMidpointQ i : ℝ)) / (10 - (referenceMidpointQ i : ℝ))) ^ 2) volume
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  exact (((hpI.add (hlI.const_mul (3 / 8))).add (hzI.const_mul (3 / 2))).const_mul
    (101 / 100)).add (hjI.const_mul 404)

/-- The midpoint-subtracted second derivative has an L² domain on every cell. -/
private theorem memLp_second_deriv_sub_midpoint (i : Fin 8000) :
    MemLp (fun x ↦ deriv (deriv (candidatePanelResidual i)) x -
      regularResidualSecond i (referenceMidpointQ i)) 2
        (volume.restrict (Ioc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))) := by
  have hab : referenceMesh.panelLeft i ≤ referenceMesh.panelRight i :=
    referenceMesh.strictMono_knot.monotone (Fin.castSucc_le_succ i)
  have he : Measurable (fun x ↦ deriv (deriv (candidatePanelResidual i)) x -
      regularResidualSecond i (referenceMidpointQ i)) :=
    (measurable_deriv _).sub measurable_const
  apply (memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (intervalIntegrable_secondDerivativeRemainderMajorant i)).mono'
      (he.pow_const 2).aestronglyMeasurable
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact second_deriv_sub_midpoint_sq_le_majorant i hx

/-- The affine midpoint theorem can use the full second derivative, including knot logs. -/
theorem memLp_second_deriv_candidatePanelResidual (i : Fin 8000) :
    MemLp (deriv (deriv (candidatePanelResidual i))) 2
      (volume.restrict (Ioc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))) := by
  convert (memLp_second_deriv_sub_midpoint i).add
    (memLp_const (regularResidualSecond i (referenceMidpointQ i))) using 1
  funext x
  exact (sub_add_cancel _ _).symm

/-- Integrating the square majorant controls the second derivative remainder. -/
theorem integral_second_deriv_sub_midpoint_sq_le_majorant (i : Fin 8000) :
    (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      (deriv (deriv (candidatePanelResidual i)) x -
        regularResidualSecond i (referenceMidpointQ i)) ^ 2) ≤
      ∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
        secondDerivativeRemainderMajorant i x := by
  have hab : referenceMesh.panelLeft i ≤ referenceMesh.panelRight i :=
    referenceMesh.strictMono_knot.monotone (Fin.castSucc_le_succ i)
  exact intervalIntegral.integral_mono_on_of_le_Ioo hab
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (memLp_second_deriv_sub_midpoint i).integrable_sq)
    (intervalIntegrable_secondDerivativeRemainderMajorant i)
    (fun _ hx ↦ second_deriv_sub_midpoint_sq_le_majorant i hx)

end DeGregorio.Certificates.Residual.Convolution
