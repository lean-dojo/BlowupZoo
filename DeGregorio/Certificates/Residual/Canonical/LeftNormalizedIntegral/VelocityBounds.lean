/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.OriginDerivative
import CAS.Calculus.Antiderivative
import CAS.IntegrationTactic -- shake: keep (cas interval-integral frontend)

/-!
# Lower divided-velocity jets on the origin interval

The continuous velocity curvature extends the checked open-panel bound
across the knots. Weighted FTC then bounds `(U/x)'` without dividing an
uncancelled velocity estimate by the coordinate. The reaction bound likewise
controls the divided transport by integrating from its zero at the origin.
-/

@[expose] public noncomputable section

open MeasureTheory Set CAS.Splines
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Curvature

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- Continuity extends the curvature bound to every closed panel before the last. -/
private theorem abs_candidateVelocityCurvature_closed_panel_le (i : Fin 8000)
    (hi : i.val < 7999) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x| ≤ 5 / 2 := by
  have hclosure := closure_Ioo (referenceMesh.strictMono_knot
    (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
  have hsub : Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) ⊆ Ioo (-10 : ℝ) 10 := by
    intro y hy
    have h := referencePanel_subset_interior i hi hy
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  apply le_on_closure
    (f := fun y ↦ |deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) y|)
    (g := fun _ ↦ (5 / 2 : ℝ)) (x := x) (fun y hy ↦ ?_)
    (by rw [hclosure]; exact (continuousOn_candidateVelocityCurvature.mono hsub).abs)
    continuousOn_const (by rwa [hclosure])
  have h := candidateCurvature_mem_cell i hi hy
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

/-- The velocity curvature is uniformly bounded on the whole closed left half. -/
theorem abs_candidateVelocityCurvature_origin_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 5) :
    |deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x| ≤ 5 / 2 := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
      exact ⟨hx.1, by linarith [hx.2]⟩)
  have hil : (i.val : ℝ) / 800 ≤ x := hi.1
  have hiv : i.val ≤ 4000 := by exact_mod_cast (show (i.val : ℝ) ≤ 4000 by linarith [hx.2])
  exact abs_candidateVelocityCurvature_closed_panel_le i (by omega) hi

/-- The first divided velocity derivative is bounded by `5/4` up to five. -/
theorem abs_deriv_dividedCandidateVelocity_origin_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 5) :
    |deriv dividedCandidateVelocity x| ≤ 5 / 4 := by
  rw [(hasDerivAt_dividedCandidateVelocity hx.ne').deriv,
    candidateDividedVelocity_first_numerator_eq_integral_left_half ⟨hx.le, hx1⟩,
    abs_div, abs_of_pos (pow_pos hx 2)]
  apply (div_le_iff₀ (pow_pos hx 2)).mpr
  have hsub : uIcc (0 : ℝ) x ⊆ Ioo (-10 : ℝ) 10 := by
    rw [uIcc_of_le hx.le]
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  calc
    _ ≤ ∫ y in (0 : ℝ)..x,
        |y * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) y| :=
      intervalIntegral.abs_integral_le_integral_abs hx.le
    _ ≤ ∫ y in (0 : ℝ)..x, (5 / 2 : ℝ) * y := by
      apply intervalIntegral.integral_mono_on hx.le
        (continuousOn_id.mul
          (continuousOn_candidateVelocityCurvature.mono hsub)).abs.intervalIntegrable
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      intro y hy
      change |y * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) y| ≤
        (5 / 2) * y
      rw [abs_mul, abs_of_nonneg hy.1]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (abs_candidateVelocityCurvature_origin_le
          (show y ∈ Icc (0 : ℝ) 5 from ⟨hy.1, hy.2.trans hx1⟩)) hy.1
    _ = _ := by cas

/-- The divided transport stays bounded because the transport vanishes at zero. -/
theorem abs_candidate_divided_transport_origin_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 5) :
    |candidateNormalization + dividedCandidateVelocity x| ≤ 3 := by
  let b (y : ℝ) := candidateNormalization * y +
    interpolatedVelocity GlobalReplay.candidateSlopes y
  have hb (y : ℝ) : HasDerivAt b
      (candidateNormalization + deriv (interpolatedVelocity GlobalReplay.candidateSlopes) y) y := by
    have hu := (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes y).differentiableAt
      |>.hasDerivAt
    convert ((hasDerivAt_id y).const_mul candidateNormalization).fun_add hu using 1 <;>
      simp only [b, id_eq, mul_one]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (hb y).differentiableAt)
    (fun y hy ↦ show ‖deriv b y‖ ≤ (3 : ℝ) by
      rw [(hb y).deriv, Real.norm_eq_abs]
      exact abs_candidate_reaction_left_half_le hy)
    (convex_Icc (0 : ℝ) 5) (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 5) ⟨hx.le, hx1⟩
  simp only [b, Real.norm_eq_abs, mul_zero, interpolatedVelocity_zero, add_zero,
    sub_zero, abs_of_pos hx] at h
  have heq : candidateNormalization + dividedCandidateVelocity x =
      (candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x) / x := by
    unfold dividedCandidateVelocity
    cas using hx.ne'
  rw [heq, abs_div, abs_of_pos hx]
  exact (div_le_iff₀ hx).mpr h

/-- The divided velocity retains its actual `5/4` Lipschitz constant through five. -/
theorem abs_dividedCandidateVelocity_sub_le {x m : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 5) (hm : m ∈ Ioc (0 : ℝ) 5) :
    |dividedCandidateVelocity x - dividedCandidateVelocity m| ≤
      (5 / 4) * |x - m| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y (hy : y ∈ Ioc (0 : ℝ) 5) ↦
      (hasDerivAt_dividedCandidateVelocity hy.1.ne').differentiableAt)
    (fun y (hy : y ∈ Ioc (0 : ℝ) 5) ↦ show ‖deriv dividedCandidateVelocity y‖ ≤
        (5 / 4 : ℝ) by
      rw [Real.norm_eq_abs]
      exact abs_deriv_dividedCandidateVelocity_origin_le hy.1 hy.2)
    (convex_Ioc (0 : ℝ) 5) hm hx

/-- The second divided velocity derivative has a uniform bound after the first cell. -/
theorem abs_deriv_two_dividedCandidateVelocity_interior_le {x : ℝ}
    (hx : x ∈ Icc (1 / 800 : ℝ) 1) :
    |deriv (deriv dividedCandidateVelocity) x| ≤ 1 / 3 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hs : (1 / 40 : ℝ) ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 40) hx0.le).mpr (by nlinarith [hx.1])
  have hj : 1 / (10 ^ 7 * Real.sqrt x) ≤ (1 / 250000 : ℝ) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hx0))).mpr
    nlinarith
  have h := abs_deriv_two_dividedCandidateVelocity_origin_le hx0 hx.2
  linarith [hx.2]

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
