/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.VelocityPrimitive
import CAS.IntegrationTactic -- shake: keep (cas interval-integral frontend)

/-!
# Third derivative of the divided velocity

Weighted FTC removes the constant third-velocity jet before division by the
coordinate. The regular contribution to `(U/x)'''` is bounded by `7/10`.
The rounded second-jet jumps give a separate explicit primitive expression;
this term is not replaced by a uniform bound at the origin.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set CAS.Splines
open DeGregorio.Profiles
open scoped Topology

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The candidate Hilbert velocity divided by the spatial coordinate. -/
def dividedCandidateVelocity (x : ℝ) : ℝ :=
  interpolatedVelocity GlobalReplay.candidateSlopes x / x

/-- The first divided derivative retains its cancelling numerator. -/
theorem hasDerivAt_dividedCandidateVelocity {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt dividedCandidateVelocity
      ((x * deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x -
        interpolatedVelocity GlobalReplay.candidateSlopes x) / x ^ 2) x := by
  have hu := (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x).differentiableAt
    |>.hasDerivAt
  convert hu.div (hasDerivAt_id x) hx using 1
  · rfl
  · cas using hx

/-- The second divided derivative is the weighted-FTC numerator divided by `x³`. -/
theorem hasDerivAt_deriv_dividedCandidateVelocity {x : ℝ}
    (hx : x ∈ Ioo (-10 : ℝ) 10) (hx0 : x ≠ 0) :
    HasDerivAt (deriv dividedCandidateVelocity)
      (candidateDividedCurvatureNumerator x / x ^ 3) x := by
  have h₀ := (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x).differentiableAt
    |>.hasDerivAt
  have h₁ := (hasDerivAt_candidateVelocityGradient hx).differentiableAt.hasDerivAt
  have hnum := ((hasDerivAt_id x).mul h₁).sub h₀
  have hd := hnum.div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx0)
  have heq : deriv dividedCandidateVelocity =ᶠ[𝓝 x] (fun y ↦
      (y * deriv (interpolatedVelocity GlobalReplay.candidateSlopes) y -
        interpolatedVelocity GlobalReplay.candidateSlopes y) / y ^ 2) := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    exact (hasDerivAt_dividedCandidateVelocity hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert hd using 1
  · rfl
  · unfold candidateDividedCurvatureNumerator
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat]
    cas using hx0

/-- The third divided derivative has one local term and one weighted primitive term. -/
theorem hasDerivAt_deriv_two_dividedCandidateVelocity (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    HasDerivAt (deriv (deriv dividedCandidateVelocity))
      ((candidateRegularThirdVelocity x + candidateThirdBoundaryError x / Real.pi) / x -
        3 / x ^ 4 * candidateDividedCurvatureNumerator x) x := by
  have hx0 : 0 < x := by
    have hl : 0 ≤ referenceMesh.panelLeft i := by
      change 0 ≤ (i.val : ℝ) / 800
      positivity
    exact hl.trans_lt hx.1
  have hx10 : x < 10 := by
    have hr : referenceMesh.panelRight i ≤ 10 := by
      change referenceMesh.knot i.succ ≤ 10
      simpa only [referenceMesh_endpoints.2] using
        referenceMesh.strictMono_knot.monotone (Fin.le_last i.succ)
    exact hx.2.trans_le hr
  have heq : deriv (deriv dividedCandidateVelocity) =ᶠ[𝓝 x]
      (fun y ↦ candidateDividedCurvatureNumerator y / y ^ 3) := by
    filter_upwards [Ioo_mem_nhds hx0 hx10] with y hy
    exact (hasDerivAt_deriv_dividedCandidateVelocity
      ⟨by linarith [hy.1], hy.2⟩ hy.1.ne').deriv
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  have hd := (hasDerivAt_candidateDividedCurvatureNumerator i hx).div
    ((hasDerivAt_id x).pow 3) (pow_ne_zero 3 hx0.ne')
  convert hd using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat]
    cas using hx0.ne'

/-- The contribution of the second-jet jumps to the third divided derivative. -/
def candidateDividedThirdJump (x : ℝ) : ℝ :=
  (candidateThirdBoundaryError x / x -
    3 / x ^ 4 * ∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y) / Real.pi

private theorem intervalIntegrable_regular_origin_moment {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun y ↦ y ^ 2 *
      (candidateRegularThirdVelocity y - candidateRegularThirdVelocity 0)) volume 0 x := by
  have hsub : uIcc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc le_rfl hx.2
  exact ((continuous_id.pow 2).continuousOn.mul
    ((continuousOn_candidateRegularThirdVelocity.mono hsub).sub
      continuousOn_const)).intervalIntegrable

/-- The regular origin modulus gives its fourth-order weighted moment bound. -/
private theorem abs_integral_regular_origin_moment_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |∫ y in (0 : ℝ)..x, y ^ 2 *
      (candidateRegularThirdVelocity y - candidateRegularThirdVelocity 0)| ≤ x ^ 4 / 10 := by
  calc
    _ ≤ ∫ y in (0 : ℝ)..x, |y ^ 2 *
        (candidateRegularThirdVelocity y - candidateRegularThirdVelocity 0)| :=
      intervalIntegral.abs_integral_le_integral_abs hx.le
    _ ≤ ∫ y in (0 : ℝ)..x, (2 / 5 : ℝ) * y ^ 3 := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hx.le
        (intervalIntegrable_regular_origin_moment ⟨hx.le, hx1⟩).abs
        ((continuous_const.mul (continuous_id.pow 3)).intervalIntegrable _ _)
      intro y hy
      rw [abs_mul, abs_sq]
      have h := mul_le_mul_of_nonneg_left
        (abs_candidateRegularThirdVelocity_sub_zero_le hy.1 (hy.2.le.trans hx1))
        (sq_nonneg y)
      convert h using 1
      cas
    _ = _ := by cas

/-- The constant third-velocity jet cancels exactly from the quotient derivative. -/
private theorem deriv_three_dividedCandidateVelocity_sub_jump_eq (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) (hx1 : x ≤ 1) :
    deriv (deriv (deriv dividedCandidateVelocity)) x - candidateDividedThirdJump x =
      (candidateRegularThirdVelocity x - candidateRegularThirdVelocity 0) / x -
        3 / x ^ 4 * ∫ y in (0 : ℝ)..x, y ^ 2 *
          (candidateRegularThirdVelocity y - candidateRegularThirdVelocity 0) := by
  have hx0 : 0 < x := by
    have hl : 0 ≤ referenceMesh.panelLeft i := by
      change 0 ≤ (i.val : ℝ) / 800
      positivity
    exact hl.trans_lt hx.1
  have hreg := intervalIntegrable_regular_origin_moment ⟨hx0.le, hx1⟩
  have he : IntervalIntegrable (fun y ↦ y ^ 2 * candidateThirdBoundaryError y)
      volume 0 x := by
    have hb : IntervalIntegrable candidateThirdBoundaryError volume 0 10 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 10)).2
        (memLp_candidateThirdBoundaryError.integrable (by norm_num))
    exact (hb.mono_set (by
      rw [uIcc_of_le hx0.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
      exact Icc_subset_Icc le_rfl (by linarith))).continuousOn_mul
        (continuous_id.pow 2).continuousOn
  have hconst : IntervalIntegrable (fun y ↦ y ^ 2 * candidateRegularThirdVelocity 0)
      volume 0 x :=
    ((continuous_id.pow 2).mul continuous_const).intervalIntegrable _ _
  have hsplit : (∫ y in (0 : ℝ)..x, y ^ 2 *
      (candidateRegularThirdVelocity y + candidateThirdBoundaryError y / Real.pi)) =
        (∫ y in (0 : ℝ)..x, y ^ 2 *
          (candidateRegularThirdVelocity y - candidateRegularThirdVelocity 0)) +
        candidateRegularThirdVelocity 0 * x ^ 3 / 3 +
          (∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y) / Real.pi := by
    have halg (y : ℝ) : y ^ 2 *
        (candidateRegularThirdVelocity y + candidateThirdBoundaryError y / Real.pi) =
      (y ^ 2 * (candidateRegularThirdVelocity y - candidateRegularThirdVelocity 0) +
        y ^ 2 * candidateRegularThirdVelocity 0) +
          (y ^ 2 * candidateThirdBoundaryError y) / Real.pi := by ring
    simp_rw [halg]
    have hc : (∫ y in (0 : ℝ)..x, y ^ 2 * candidateRegularThirdVelocity 0) =
        candidateRegularThirdVelocity 0 * x ^ 3 / 3 := by
      generalize candidateRegularThirdVelocity 0 = c
      cas
    rw [intervalIntegral.integral_add (hreg.add hconst) (he.div_const _),
      intervalIntegral.integral_add hreg hconst, intervalIntegral.integral_div, hc]
  rw [(hasDerivAt_deriv_two_dividedCandidateVelocity i hx).deriv,
    candidateDividedCurvatureNumerator_eq_integral ⟨hx0.le, hx1⟩, hsplit]
  unfold candidateDividedThirdJump
  generalize (∫ y in (0 : ℝ)..x, y ^ 2 *
    (candidateRegularThirdVelocity y - candidateRegularThirdVelocity 0)) = A
  generalize (∫ y in (0 : ℝ)..x, y ^ 2 * candidateThirdBoundaryError y) = B
  cas using hx0.ne' Real.pi_ne_zero

/-- The third divided derivative, after the explicit jump contribution, is at most `0.7`. -/
theorem abs_deriv_three_dividedCandidateVelocity_sub_jump_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) (hx1 : x ≤ 1) :
    |deriv (deriv (deriv dividedCandidateVelocity)) x - candidateDividedThirdJump x| ≤
      7 / 10 := by
  have hx0 : 0 < x := by
    have hl : 0 ≤ referenceMesh.panelLeft i := by
      change 0 ≤ (i.val : ℝ) / 800
      positivity
    exact hl.trans_lt hx.1
  rw [deriv_three_dividedCandidateVelocity_sub_jump_eq i hx hx1]
  have h₁ : |(candidateRegularThirdVelocity x - candidateRegularThirdVelocity 0) / x| ≤
      2 / 5 := by
    rw [abs_div, abs_of_pos hx0]
    exact (div_le_iff₀ hx0).mpr (abs_candidateRegularThirdVelocity_sub_zero_le hx0 hx1)
  have h₂ : |3 / x ^ 4 * ∫ y in (0 : ℝ)..x, y ^ 2 *
      (candidateRegularThirdVelocity y - candidateRegularThirdVelocity 0)| ≤ 3 / 10 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / x ^ 4)]
    have h := mul_le_mul_of_nonneg_left (abs_integral_regular_origin_moment_le hx0 hx1)
      (by positivity : (0 : ℝ) ≤ 3 / x ^ 4)
    convert h using 1
    cas using hx0.ne'
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
