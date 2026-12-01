/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.BoundaryOrigin
public import DeGregorio.Certificates.Residual.Convolution.ThirdBoundaryIntegral
public import PDE.Analysis.Calculus.Deriv.CountableExceptionalSet
public import PDE.Analysis.Fourier.HilbertTransform.LogPotential.Quadratic
public import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Table
public import DeGregorio.Certificates.Residual.Convolution.ResidualVariation

/-!
# The origin moment of the third velocity derivative

The combination `x² U'' - 2 x U' + 2 U` differentiates to `x² U'''`.
The fundamental theorem off the finite knot set identifies it with its
weighted primitive. All candidate second-jet logarithms remain in this identity;
continuity of the velocity curvature, rather than a third derivative at the
knots, suffices.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis CAS.Splines
open CAS.Analysis
open DeGregorio.Profiles
open scoped Topology

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The continuous log-panel formula for the candidate velocity curvature. -/
def candidateCurvatureFormula (x : ℝ) : ℝ :=
  Real.pi⁻¹ *
    ((∑ i : Fin 8000,
      (polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
        polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x))) +
      GlobalReplay.candidateSlopes (Fin.last 8000) *
        (Real.log (x + 10) - Real.log (x - 10)))

/-- Interior knot crossings preserve the curvature formula's continuity. -/
private theorem continuousOn_candidateCurvatureFormula :
    ContinuousOn candidateCurvatureFormula (Ioo (-10 : ℝ) 10) := by
  have hp (i : Fin 8000) :
      (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.natDegree ≤ 2 :=
    (profilePanel GlobalReplay.candidateSlopes i).derivative.natDegree_derivative_le.trans
      ((Nat.sub_le _ _).trans
        ((profilePanel GlobalReplay.candidateSlopes i).natDegree_derivative_le.trans
          (Nat.sub_le_sub_right
            (((referenceInput GlobalReplay.candidateSlopes).polynomialData
              referenceMesh).degree_le i) 1)))
  have hsum : Continuous (fun x : ℝ ↦ ∑ i : Fin 8000,
      (polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
        polynomialLogPanel (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x))) := by
    apply continuous_finsetSum
    intro i _
    have h := PDE.Analysis.continuous_polynomialLogPanel
      (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative (hp i)
      (referenceMesh.panelLeft i) (referenceMesh.panelRight i)
    exact h.sub (h.comp continuous_neg)
  intro x hx
  have hp : x + 10 ≠ 0 := by linarith [hx.1]
  have hm : x - 10 ≠ 0 := by linarith [hx.2]
  exact (hsum.continuousAt.add
    ((((continuousAt_id.add continuousAt_const).log hp).sub
      ((continuousAt_id.sub continuousAt_const).log hm)).const_mul _)).const_mul
        Real.pi⁻¹ |>.continuousWithinAt

/-- The same continuous curvature formula gives the ordinary derivative at every interior knot. -/
theorem hasDerivAt_candidateVelocityGradient {x : ℝ} (hx : x ∈ Ioo (-10 : ℝ) 10) :
    HasDerivAt (deriv (interpolatedVelocity GlobalReplay.candidateSlopes))
      (candidateCurvatureFormula x) x := by
  have he : deriv (interpolatedVelocity GlobalReplay.candidateSlopes) =
      hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) :=
    funext fun y ↦ (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes y).deriv
  rw [he]
  have hc := continuous_hilbertPV_of_lipschitzWith_compactSupport
    (exists_lipschitzWith_interpolatedProfile GlobalReplay.candidateSlopes).choose_spec
    (hasCompactSupport_interpolatedProfile GlobalReplay.candidateSlopes)
  apply PDE.Analysis.Calculus.hasDerivAt_on_Ioo_of_off_countable
    ((countable_range referenceMesh.knot).union
      (countable_range (fun k ↦ -referenceMesh.knot k))) hc.continuousOn
    continuousOn_candidateCurvatureFormula _ hx
  intro y hy
  apply hasDerivAt_hilbertPV_interpolatedProfile
  · intro k hk
    exact hy.2 (Or.inl ⟨k, hk.symm⟩)
  · intro k hk
    apply hy.2 (Or.inr ⟨k, ?_⟩)
    linarith

/-- The candidate curvature is continuous throughout the open support, including zero. -/
theorem continuousOn_candidateVelocityCurvature :
    ContinuousOn (deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)))
      (Ioo (-10 : ℝ) 10) :=
  continuousOn_candidateCurvatureFormula.congr fun _ hx ↦
    (hasDerivAt_candidateVelocityGradient hx).deriv

/-- Weighted FTC identifies the first divided-velocity numerator on the left half. -/
theorem candidateDividedVelocity_first_numerator_eq_integral_left_half {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 5) :
    x * deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x -
        interpolatedVelocity GlobalReplay.candidateSlopes x =
      ∫ y in (0 : ℝ)..x,
        y * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) y := by
  have hsub : uIcc (0 : ℝ) x ⊆ Ioo (-10 : ℝ) 10 := by
    rw [uIcc_of_le hx.1]
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩
  have hi : IntervalIntegrable (fun y ↦
      y * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) y)
      volume 0 x :=
    (continuousOn_id.mul (continuousOn_candidateVelocityCurvature.mono hsub)).intervalIntegrable
  have hd (y : ℝ) (hy : y ∈ uIcc (0 : ℝ) x) :
      HasDerivAt (fun z ↦ z * deriv (interpolatedVelocity GlobalReplay.candidateSlopes) z -
        interpolatedVelocity GlobalReplay.candidateSlopes z)
        (y * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) y) y := by
    have hu := (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes y).differentiableAt
      |>.hasDerivAt
    have hdu := (hasDerivAt_candidateVelocityGradient (hsub hy)).differentiableAt.hasDerivAt
    convert ((hasDerivAt_id y).mul hdu).sub hu using 1
    · rfl
    · simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [zero_mul, interpolatedVelocity_zero, sub_zero] using h.symm

/-- The checked panel reaction bounds hold throughout the closed left half. -/
theorem abs_candidate_reaction_left_half_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 5) :
    |candidateNormalization + deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x| ≤
      3 := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
      exact ⟨hx.1, by linarith [hx.2]⟩)
  exact abs_candidate_reaction_le i (RemainderBounds.remainder_checked i) hi

/-- Removing the jump logarithms leaves a continuous velocity jet on the left half. -/
theorem continuousOn_candidateRegularThirdVelocity_left_half :
    ContinuousOn candidateRegularThirdVelocity (Icc (0 : ℝ) 5) := by
  intro x hx
  have hp : x + 10 ≠ 0 := by linarith [hx.1]
  have hm : x - 10 ≠ 0 := by linarith [hx.2]
  have hn : -x - 10 ≠ 0 := by linarith [hx.1]
  have hlog : ContinuousAt (fun y ↦ evenKnotLog y 10) x :=
    ((continuousAt_id.sub continuousAt_const).log hm).add
      ((continuousAt_id.neg.sub continuousAt_const).log hn)
  have hr : ContinuousAt (fun y : ℝ ↦ 1 / (y + 10) - 1 / (y - 10)) x :=
    (continuousAt_const.div (continuousAt_id.add continuousAt_const) hp).sub
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hm)
  exact ((continuous_candidate_velocityThirdSource.continuousAt.add
    ((hlog.const_mul _).add (hr.const_mul _))).div_const Real.pi).continuousWithinAt

/-- The regular part has no singularity on the closed origin interval. -/
theorem continuousOn_candidateRegularThirdVelocity :
    ContinuousOn candidateRegularThirdVelocity (Icc (0 : ℝ) 1) := by
  exact continuousOn_candidateRegularThirdVelocity_left_half.mono
    (Icc_subset_Icc le_rfl (by norm_num))

/-- The third derivative, including every jump logarithm, is integrable up to zero. -/
theorem intervalIntegrable_candidateThirdVelocity {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun y ↦ candidateRegularThirdVelocity y +
      candidateThirdBoundaryError y / Real.pi) volume 0 x := by
  have hr : IntervalIntegrable candidateRegularThirdVelocity volume 0 x :=
    (continuousOn_candidateRegularThirdVelocity.mono (by
      rw [uIcc_of_le hx.1]
      exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable
  have he : IntervalIntegrable candidateThirdBoundaryError volume 0 10 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 10)).2
      (memLp_candidateThirdBoundaryError.integrable (by norm_num))
  have hsub : uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) 10 := by
    rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
    exact Icc_subset_Icc le_rfl (by linarith [hx.2])
  exact hr.add ((he.mono_set hsub).div_const Real.pi)

/-- The linear velocity jet cancels in this primitive numerator. -/
def candidateDividedCurvatureNumerator (x : ℝ) : ℝ :=
  x ^ 2 * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x -
    2 * x * deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x +
      2 * interpolatedVelocity GlobalReplay.candidateSlopes x

/-- On each open panel the cancellation leaves precisely the weighted third derivative. -/
theorem hasDerivAt_candidateDividedCurvatureNumerator (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    HasDerivAt candidateDividedCurvatureNumerator
      (x ^ 2 * (candidateRegularThirdVelocity x +
        candidateThirdBoundaryError x / Real.pi)) x := by
  have h₀ := (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x).differentiableAt
    |>.hasDerivAt
  have hxI : x ∈ Ioo (-10 : ℝ) 10 := by
    have hl : 0 ≤ referenceMesh.panelLeft i := by
      change 0 ≤ (i.val : ℝ) / 800
      positivity
    have hr : referenceMesh.panelRight i ≤ 10 := by
      change referenceMesh.knot i.succ ≤ 10
      simpa only [referenceMesh_endpoints.2] using
        referenceMesh.strictMono_knot.monotone (Fin.le_last i.succ)
    constructor <;> linarith [hx.1, hx.2]
  have h₁ := (hasDerivAt_candidateVelocityGradient hxI).differentiableAt.hasDerivAt
  have h₂ := hasDerivAt_candidate_velocityCurvature_split i hx
  have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by cas
  have hl : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by cas
  have hd := ((hp.mul h₂).sub (hl.mul h₁)).add (h₀.const_mul 2)
  convert hd using 1
  · rfl
  · ring

/-- Weighted FTC for the candidate, with the rounded-slope logarithms included. -/
theorem candidateDividedCurvatureNumerator_eq_integral {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    candidateDividedCurvatureNumerator x =
      ∫ y in (0 : ℝ)..x, y ^ 2 * (candidateRegularThirdVelocity y +
        candidateThirdBoundaryError y / Real.pi) := by
  have hsub : uIcc (0 : ℝ) x ⊆ Ioo (-10 : ℝ) 10 := by
    rw [uIcc_of_le hx.1]
    intro y hy
    constructor <;> linarith [hy.1, hy.2, hx.2]
  have hvel : Continuous (interpolatedVelocity GlobalReplay.candidateSlopes) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x).continuousAt
  have hgrad : Continuous (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) := by
    have he : deriv (interpolatedVelocity GlobalReplay.candidateSlopes) =
        hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) :=
      funext fun y ↦ (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes y).deriv
    rw [he]
    exact continuous_hilbertPV_of_lipschitzWith_compactSupport
      (exists_lipschitzWith_interpolatedProfile GlobalReplay.candidateSlopes).choose_spec
      (hasCompactSupport_interpolatedProfile GlobalReplay.candidateSlopes)
  have hc : ContinuousOn candidateDividedCurvatureNumerator (uIcc 0 x) :=
    (((continuous_id.pow 2).continuousOn.mul
      (continuousOn_candidateVelocityCurvature.mono hsub)).sub
        ((continuous_const.mul continuous_id).continuousOn.mul hgrad.continuousOn)).add
          (continuous_const.mul hvel).continuousOn
  have hi := (intervalIntegrable_candidateThirdVelocity hx).continuousOn_mul
    (continuous_id.pow 2).continuousOn
  have h := integral_eq_of_hasDerivAt_off_countable
    candidateDividedCurvatureNumerator
    (fun y ↦ y ^ 2 * (candidateRegularThirdVelocity y +
      candidateThirdBoundaryError y / Real.pi))
    (countable_range referenceMesh.knot) hc (fun y hy ↦ by
      have hy0 : 0 < y := by simpa only [min_eq_left hx.1] using hy.1.1
      have hyx : y < x := by simpa only [max_eq_right hx.1] using hy.1.2
      obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
        (show y ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
          rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
          exact ⟨hy0.le, by linarith [hx.2]⟩)
      apply hasDerivAt_candidateDividedCurvatureNumerator i
      exact ⟨lt_of_le_of_ne hi.1 (fun he ↦ hy.2 ⟨i.castSucc, he⟩),
        lt_of_le_of_ne hi.2 (fun he ↦ hy.2 ⟨i.succ, he.symm⟩)⟩) hi
  simpa only [candidateDividedCurvatureNumerator, zero_pow (by norm_num : 2 ≠ 0),
    zero_mul, mul_zero, sub_zero, zero_add, interpolatedVelocity_zero] using h.symm

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
