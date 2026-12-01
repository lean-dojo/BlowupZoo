/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Analysis.SpecialFunctions.Log.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Stability.Refined.Canonical.CurvatureKnots
public import DeGregorio.Certificates.Residual.Canonical.DerivativeTransfer
public import DeGregorio.Certificates.Residual.Quadrature.LogConvolution
public import DeGregorio.Certificates.Residual.Convolution.SharpJets
public import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Table

/-!
# Canonical curvature transfer for the comparison margins

The regular part of the velocity curvature is the odd second-jet logarithmic
convolution. Its canonical-to-candidate error is uniformly at most `10⁻¹⁰`,
including both support endpoints. The support-slope logarithm is kept separate.
Consequently the sharp integral translation estimate gives a closed-panel
enclosure without differentiating the logarithmic kernel at its singularity.
-/

@[expose] public noncomputable section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open Set MeasureTheory PDE.Analysis CAS.Splines Profiles Certificates.Residual
open CAS.Analysis
open scoped Polynomial

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "candidate" => GlobalReplay.candidateSlopes

/-- The regular second-jet convolution, with the support logarithm removed. -/
def regularCurvature (slopes : Fin 8001 → ℝ) (x : ℝ) : ℝ :=
  reflectedPolynomialLogSum
    (fun i ↦ (profilePanel slopes i).derivative.derivative) (-1) x / Real.pi

/-- The canonical curvature is its regular convolution plus the exact support-slope term. -/
theorem velocity_curvature_eq_regular {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    deriv (deriv u₀) x = regularCurvature exactSlopes x +
      exactSlopes (Fin.last 8000) / Real.pi *
        (Real.log (x + 10) - Real.log (x - 10)) := by
  rw [velocity_curvature_eq hx]
  simp only [curvatureFormula, regularCurvature, reflectedPolynomialLogSum,
    neg_one_mul, ← sub_eq_add_neg]
  cas

private theorem polynomialLogPanel_sub (p q : ℝ[X]) (a b x : ℝ) :
    polynomialLogPanel (p - q) a b x =
      polynomialLogPanel p a b x - polynomialLogPanel q a b x := by
  simp only [← integral_polynomial_mul_log_sub, Polynomial.eval_sub, sub_mul]
  apply intervalIntegral.integral_sub
  · simpa only [← neg_sub x, Real.log_neg_eq_log] using
      intervalIntegrable_polynomial_mul_log p a b x
  · simpa only [← neg_sub x, Real.log_neg_eq_log] using
      intervalIntegrable_polynomial_mul_log q a b x

private theorem reflectedPolynomialLogSum_sub
    (p q : Fin 8000 → ℝ[X]) (x : ℝ) :
    reflectedPolynomialLogSum (fun i ↦ p i - q i) (-1) x =
      reflectedPolynomialLogSum p (-1) x - reflectedPolynomialLogSum q (-1) x := by
  simp only [reflectedPolynomialLogSum, polynomialLogPanel_sub, neg_one_mul,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cas

/-- The verified slope residual controls the regular curvature uniformly on the closed support. -/
private theorem abs_regularCurvature_error_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    |regularCurvature exactSlopes x - regularCurvature candidate x| ≤
      1 / 10000000000 := by
  let p (i : Fin 8000) :=
    (profilePanel exactSlopes i).derivative.derivative -
      (profilePanel candidate i).derivative.derivative
  have hp (i : Fin 8000) (y : ℝ)
      (hy : y ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
      |(p i).eval y| ≤ 4800 * GlobalReplay.slopeError := by
    simpa only [p, Polynomial.eval_sub] using abs_panel_second_error_le i hy
  have h := abs_reflectedPolynomialLogSum_sub_le p (s := -1) (by norm_num) hp x 0
  have hz : reflectedPolynomialLogSum p (-1) 0 = 0 := by
    simp [reflectedPolynomialLogSum]
  rw [hz, sub_zero] at h
  have hk := CAS.Analysis.integral_abs_log_sub_le
    (a := -10) (b := 10) (ε := 1) (x := x) (m := 0) (by norm_num) (by norm_num)
  have hkernel :
      (∫ y in (-10 : ℝ)..10, |Real.log (x - y) - Real.log (0 - y)|) ≤ 204 := by
    rw [sub_zero, abs_of_nonneg hx.1] at hk
    linarith [hx.2]
  have hmul := mul_le_mul_of_nonneg_left hkernel
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4800) GlobalReplay.slopeError_pos.le)
  have hnum : |reflectedPolynomialLogSum p (-1) x| ≤ 979200 * GlobalReplay.slopeError :=
    h.trans (hmul.trans_eq (by norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator]))
  unfold regularCurvature
  rw [← sub_div, ← reflectedPolynomialLogSum_sub, abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  change |reflectedPolynomialLogSum p (-1) x| ≤ _
  have hsmall : 979200 * GlobalReplay.slopeError ≤ (3 : ℝ) / 10000000000 := by
    norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator]
  exact hnum.trans (hsmall.trans (by linarith [Real.pi_gt_three]))

/-- A canonical regular curvature differs by at most `0.00271` from the frozen midpoint
throughout a closed paper panel, including every interior spline knot. -/
theorem abs_regularCurvature_sub_candidate_midpoint_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |regularCurvature exactSlopes x - regularCurvature candidate (referenceMidpointQ i)| ≤
      271 / 100000 := by
  have hx' := mem_support_of_mem_referencePanel i hx
  have hm := Convolution.referenceMidpoint_mem_panel i
  have hm' := mem_support_of_mem_referencePanel i ⟨hm.1.le, hm.2.le⟩
  have he := abs_regularCurvature_error_le hx'
  have hv := abs_reflectedPolynomialLogSum_sub_le_half_cell
    (fun j ↦ (profilePanel candidate j).derivative.derivative)
    (s := -1) (M := 13 / 25) (by norm_num) (by norm_num)
    (fun j y hy ↦ Convolution.abs_candidate_second_jet_le_of_checked j
      (Convolution.sharpSource_checked j) hy) hx' hm'
    (Nonlocal.Canonical.Convolution.abs_sub_referenceMidpoint_le i hx)
  have hv' : |regularCurvature candidate x -
      regularCurvature candidate (referenceMidpointQ i)| ≤ 13 / 4800 := by
    unfold regularCurvature
    rw [← sub_div, abs_div, abs_of_pos Real.pi_pos]
    apply (div_le_iff₀ Real.pi_pos).mpr
    exact hv.trans (by linarith [Real.pi_gt_three])
  have ht := abs_sub_le (regularCurvature exactSlopes x) (regularCurvature candidate x)
    (regularCurvature candidate (referenceMidpointQ i))
  linarith

end DeGregorio.Stability.Refined.Canonical.Margins
