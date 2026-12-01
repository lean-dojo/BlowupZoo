/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.OriginDerivative
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.Tail
public import CAS.Continuum.Quadrature.MidpointLipschitzSquare
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.OriginDerivative
public meta import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.Tail
public meta import CAS.Continuum.Quadrature.MidpointLipschitzSquare
public meta import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import CAS.Calculus.Antiderivative
import CAS.IntegrationTactic -- shake: keep (cas interval-integral frontend)

/-!
# The candidate integral on the first cell

The integrable derivative majorant gives a midpoint displacement estimate with
an additive `10⁻⁸` error. Integrating the mixed term with the midpoint value
certifies the complete first cell, including its logarithmic origin behavior.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open CAS.Continuum RationalInterval

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- Integrating the derivative between positive points of the first cell. -/
private theorem abs_candidateLeftNormalizedResidual_sub_first_cell_le {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 800) :
    |candidateLeftNormalizedResidual b - candidateLeftNormalizedResidual a| ≤
      (b - a) / 6 + (2 / 10 ^ 7) * (Real.sqrt b - Real.sqrt a) := by
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      DifferentiableAt ℝ candidateLeftNormalizedResidual x :=
    (hasDerivAt_normalized_firstPanel
      ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩).differentiableAt
  have hc : ContinuousOn candidateLeftNormalizedResidual (Icc a b) :=
    fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  have hB : ContinuousOn (fun x : ℝ ↦ 1 / 6 + 1 / (10 ^ 7 * Real.sqrt x))
      (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx
    have hn : (10 ^ 7 : ℝ) * Real.sqrt x ≠ 0 :=
      mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (ha.trans_le hx.1))
    exact (continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.mul Real.continuous_sqrt.continuousAt) hn)).continuousWithinAt
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le hab hc
    (fun x hx ↦ (hd x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt)
    (Filter.Eventually.of_forall fun x hx ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_deriv_candidateLeftNormalizedResidual_first_cell_le
          ⟨ha.trans hx.1, hx.2.trans hb⟩) hB.intervalIntegrable
  have hi : (∫ x in a..b, (1 / 6 : ℝ) + 1 / (10 ^ 7 * Real.sqrt x)) =
      (b - a) / 6 + (2 / 10 ^ 7) * (Real.sqrt b - Real.sqrt a) := by
    cas using ha
  simpa only [Real.norm_eq_abs, hi] using h

/-- The entire logarithmic contribution costs at most `10⁻⁸` in first-cell displacement. -/
private theorem abs_candidateLeftNormalizedResidual_sub_midpoint_first_cell_le {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 800)) :
    |candidateLeftNormalizedResidual x - candidateLeftNormalizedResidual (1 / 1600)| ≤
      (1 / 6) * |x - 1 / 1600| + 1 / 10 ^ 8 := by
  have hs {y : ℝ} (hy1 : y < 1 / 800) :
      Real.sqrt y ≤ 1 / 20 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · linarith
  rcases le_total x (1 / 1600) with hxm | hmx
  · have h := abs_candidateLeftNormalizedResidual_sub_first_cell_le hx.1 hxm (by norm_num)
    rw [abs_sub_comm] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hxm)]
    have hr := hs (by norm_num : (1 / 1600 : ℝ) < 1 / 800)
    nlinarith [Real.sqrt_nonneg x]
  · have h := abs_candidateLeftNormalizedResidual_sub_first_cell_le
      (by norm_num : (0 : ℝ) < 1 / 1600) hmx hx.2
    rw [abs_of_nonneg (sub_nonneg.mpr hmx)]
    have hr := hs hx.2
    nlinarith [Real.sqrt_nonneg (1 / 1600)]

/-- The existing residual enclosure gives the first midpoint amplitude. -/
private theorem abs_candidateLeftNormalizedResidual_first_midpoint_le :
    |candidateLeftNormalizedResidual (1 / 1600)| ≤ 41 / 10 ^ 6 := by
  have hcheck : (residualInterval 0).absMax * 1600 ^ 2 ≤ (41 / 10 ^ 6 : ℚ) := by
    cega [fast]
  have h := abs_le_absMax (residualInterval_candidate_sound 0)
  have hq := (Rat.cast_le (K := ℝ)).mpr hcheck
  push_cast at hq
  have hm : (referenceMidpointQ 0 : ℝ) = 1 / 1600 := by norm_num [referenceMidpointQ]
  rw [candidateLeftNormalizedResidual_eq_panel 0 (by
    norm_num [Profiles.referenceMesh, CAS.Splines.StrictKnotMesh.panelLeft,
      CAS.Splines.StrictKnotMesh.panelRight, CAS.Splines.StrictKnotMesh.knot]),
    abs_div]
  rw [hm] at h
  norm_num
  nlinarith

/-- The candidate first-cell integral is at most `1.2·10⁻¹¹`. -/
theorem integral_candidateLeftNormalizedResidual_sq_first_cell_le :
    (∫ x in (0 : ℝ)..(1 / 800), candidateLeftNormalizedResidual x ^ 2) ≤
      12 / 10 ^ 12 := by
  have h := integral_sq_le_of_midpoint_abs_bound
    (g := candidateLeftNormalizedResidual) (a := 0) (b := 1 / 800)
    (A := 41 / 10 ^ 6 + 1 / 10 ^ 8) (M := 1 / 6) (by norm_num) (fun x hx ↦ by
      have ht := abs_add_le
        (candidateLeftNormalizedResidual x - candidateLeftNormalizedResidual (1 / 1600))
        (candidateLeftNormalizedResidual (1 / 1600))
      rw [sub_add_cancel] at ht
      have hv := abs_candidateLeftNormalizedResidual_sub_midpoint_first_cell_le hx
      have hm := abs_candidateLeftNormalizedResidual_first_midpoint_le
      norm_num only [zero_add, div_div] at *
      linarith)
  exact h.trans (by norm_num)

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
