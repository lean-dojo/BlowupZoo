/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.VelocityBounds

/-!
# Velocity primitives through the left half

The origin weighted fundamental theorem extends to every point through five.
The curvature remains continuous at interior spline knots. Its third
derivative is integrated off that finite set, retaining every jump logarithm.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set CAS.Splines
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

open LeftNormalizedIntegral

/-- The third derivative is integrable on any interval inside the left half. -/
private theorem intervalIntegrable_candidateThirdVelocity {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 5) (hb : b ∈ Icc (0 : ℝ) 5) :
    IntervalIntegrable (fun y ↦ candidateRegularThirdVelocity y +
      candidateThirdBoundaryError y / Real.pi) volume a b := by
  have hs : uIcc a b ⊆ Icc (0 : ℝ) 5 := uIcc_subset_Icc ha hb
  have hr : IntervalIntegrable candidateRegularThirdVelocity volume a b :=
    (continuousOn_candidateRegularThirdVelocity_left_half.mono hs).intervalIntegrable
  have he : IntervalIntegrable candidateThirdBoundaryError volume 0 10 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 10)).2
      (memLp_candidateThirdBoundaryError.integrable (by norm_num))
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 10 := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
    exact hs.trans (Icc_subset_Icc le_rfl (by norm_num))
  exact hr.add ((he.mono_set hsub).div_const Real.pi)

private theorem exists_open_panel {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 5)
    (hk : x ∉ Set.range referenceMesh.knot) :
    ∃ i : Fin 8000, x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
      exact ⟨hx.1.le, by linarith [hx.2]⟩)
  exact ⟨i, lt_of_le_of_ne hi.1 (fun he ↦ hk ⟨i.castSucc, he⟩),
    lt_of_le_of_ne hi.2 (fun he ↦ hk ⟨i.succ, he.symm⟩)⟩

/-- Integration of the third derivative recovers the curvature displacement. -/
theorem candidateVelocityCurvature_sub_eq_integral {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 5) (hb : b ∈ Icc (0 : ℝ) 5) :
    deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) b -
        deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) a =
      ∫ y in a..b, (candidateRegularThirdVelocity y +
        candidateThirdBoundaryError y / Real.pi) := by
  have hs : uIcc a b ⊆ Icc (0 : ℝ) 5 := uIcc_subset_Icc ha hb
  have hi : uIcc a b ⊆ Ioo (-10 : ℝ) 10 := by
    intro y hy
    have h := hs hy
    constructor <;> linarith [h.1, h.2]
  have h := integral_eq_of_hasDerivAt_off_countable
    (deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)))
    (fun y ↦ candidateRegularThirdVelocity y + candidateThirdBoundaryError y / Real.pi)
    (countable_range referenceMesh.knot) (continuousOn_candidateVelocityCurvature.mono hi)
    (fun y hy ↦ by
      have hy0 : 0 < y := lt_of_le_of_lt (le_min ha.1 hb.1) hy.1.1
      have hy5 : y < 5 := lt_of_lt_of_le hy.1.2 (max_le ha.2 hb.2)
      obtain ⟨i, hi⟩ := exists_open_panel ⟨hy0, hy5⟩ hy.2
      exact hasDerivAt_candidate_velocityCurvature_split i hi)
    (intervalIntegrable_candidateThirdVelocity ha hb)
  exact h.symm

/-- Weighted FTC retains the origin cancellation for every target through five. -/
theorem candidateDividedCurvatureNumerator_eq_integral {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 5) :
    candidateDividedCurvatureNumerator x =
      ∫ y in (0 : ℝ)..x, y ^ 2 * (candidateRegularThirdVelocity y +
        candidateThirdBoundaryError y / Real.pi) := by
  have hsub : uIcc (0 : ℝ) x ⊆ Ioo (-10 : ℝ) 10 := by
    rw [uIcc_of_le hx.1]
    intro y hy
    constructor <;> linarith [hy.1, hy.2, hx.2]
  have hvel : Continuous (interpolatedVelocity GlobalReplay.candidateSlopes) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes y).continuousAt
  have hgrad : ContinuousOn (deriv (interpolatedVelocity GlobalReplay.candidateSlopes))
      (Ioo (-10 : ℝ) 10) :=
    fun y hy ↦ (hasDerivAt_candidateVelocityGradient hy).continuousAt.continuousWithinAt
  have hc : ContinuousOn candidateDividedCurvatureNumerator (uIcc 0 x) :=
    (((continuous_id.pow 2).continuousOn.mul
      (continuousOn_candidateVelocityCurvature.mono hsub)).sub
        ((continuous_const.mul continuous_id).continuousOn.mul (hgrad.mono hsub))).add
          (continuous_const.mul hvel).continuousOn
  have hi := (intervalIntegrable_candidateThirdVelocity
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 5 by norm_num) hx).continuousOn_mul
    (continuous_id.pow 2).continuousOn
  have h := integral_eq_of_hasDerivAt_off_countable candidateDividedCurvatureNumerator
    (fun y ↦ y ^ 2 * (candidateRegularThirdVelocity y +
      candidateThirdBoundaryError y / Real.pi))
    (countable_range referenceMesh.knot) hc (fun y hy ↦ by
      have hy0 : 0 < y := by simpa only [min_eq_left hx.1] using hy.1.1
      have hyx : y < x := by simpa only [max_eq_right hx.1] using hy.1.2
      obtain ⟨i, hi⟩ := exists_open_panel ⟨hy0, hyx.trans_le hx.2⟩ hy.2
      exact hasDerivAt_candidateDividedCurvatureNumerator i hi) hi
  simpa only [candidateDividedCurvatureNumerator, zero_pow (by norm_num : 2 ≠ 0),
    zero_mul, mul_zero, sub_zero, zero_add, interpolatedVelocity_zero] using h.symm

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
