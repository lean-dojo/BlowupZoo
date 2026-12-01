/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.CoefficientEnvelopes

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.FirstPanel
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.ProfileCoefficients
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.ProfileLipschitz

/-!
# Whole-panel bounds for the divided candidate profile

Dividing a cubic by the coordinate leaves a quadratic and one reciprocal term.
Its third derivative therefore depends only on the cubic's constant coefficient
at the origin. The checks below use the frozen Hermite coefficients;
they bound the complete panels, including their endpoints away from zero.

On the first panel the constant coefficient vanishes exactly. The nonzero
quadratic rounding term is retained in the first divided derivative.
-/

@[expose] public noncomputable section

open Filter Set CAS.Splines
open DeGregorio.Profiles
open scoped Topology

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The candidate panel divided by the coordinate. -/
def dividedCandidatePanel (i : Fin 8000) (x : ℝ) : ℝ :=
  (profilePanel GlobalReplay.candidateSlopes i).eval x / x

/-- The reciprocal term is the only nonpolynomial term in a divided cubic. -/
private theorem dividedCandidatePanel_eq (i : Fin 8000) {x : ℝ} (hx : x ≠ 0) :
    dividedCandidatePanel i x =
      (candidatePanelCoefficients i 0 0 : ℝ) / x +
        (candidatePanelCoefficients i 0 1 : ℝ) +
        (candidatePanelCoefficients i 0 2 : ℝ) * x +
        (candidatePanelCoefficients i 0 3 : ℝ) * x ^ 2 := by
  have h := candidatePanelCoefficients_sound 0 i 0 x
  norm_num [Fin.sum_univ_four] at h
  rw [dividedCandidatePanel, h]
  cas using hx

/-- The divided profile is bounded by `1.002` on every positive panel point: the profile
vanishes at the origin and has Lipschitz constant `1.002`. -/
theorem abs_dividedCandidatePanel_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) (hx0 : 0 < x) :
    |dividedCandidatePanel i x| ≤ 501 / 500 := by
  have hx10 : x ≤ 10 := by
    have hr : referenceMesh.panelRight i ≤ 10 := by
      change referenceMesh.knot i.succ ≤ 10
      simpa only [referenceMesh_endpoints.2] using
        referenceMesh.strictMono_knot.monotone (Fin.le_last i.succ)
    exact hx.2.trans hr
  have hz : interpolatedProfile GlobalReplay.candidateSlopes 0 = 0 :=
    (referenceInput GlobalReplay.candidateSlopes).compactOddProfile_zero referenceMesh
  have h := ThirdSource.abs_profile_sub_le
    (show x ∈ Icc (-10 : ℝ) 10 from ⟨by linarith, hx10⟩)
    (by norm_num : (0 : ℝ) ∈ Icc (-10 : ℝ) 10)
  rw [hz, sub_zero, sub_zero, abs_of_pos hx0,
    interpolatedProfile_eq_panel GlobalReplay.candidateSlopes i hx] at h
  rw [dividedCandidatePanel, abs_div, abs_of_pos hx0]
  exact (div_le_iff₀ hx0).mpr h

/-- The ordinary first derivative is valid at every nonzero point of the panel polynomial. -/
theorem hasDerivAt_dividedCandidatePanel (i : Fin 8000) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (dividedCandidatePanel i)
      (-(candidatePanelCoefficients i 0 0 : ℝ) / x ^ 2 +
        (candidatePanelCoefficients i 0 2 : ℝ) +
        2 * (candidatePanelCoefficients i 0 3 : ℝ) * x) x := by
  have heq : dividedCandidatePanel i =ᶠ[𝓝 x] (fun y : ℝ ↦
      (candidatePanelCoefficients i 0 0 : ℝ) / y +
        (candidatePanelCoefficients i 0 1 : ℝ) +
        (candidatePanelCoefficients i 0 2 : ℝ) * y +
        (candidatePanelCoefficients i 0 3 : ℝ) * y ^ 2) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact dividedCandidatePanel_eq i hy
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  cas using hx

/-- The second divided derivative retains the constant coefficient's reciprocal cube. -/
theorem hasDerivAt_deriv_dividedCandidatePanel (i : Fin 8000) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (dividedCandidatePanel i))
      (2 * (candidatePanelCoefficients i 0 0 : ℝ) / x ^ 3 +
        2 * (candidatePanelCoefficients i 0 3 : ℝ)) x := by
  have heq : deriv (dividedCandidatePanel i) =ᶠ[𝓝 x] (fun y : ℝ ↦
      -(candidatePanelCoefficients i 0 0 : ℝ) / y ^ 2 +
        (candidatePanelCoefficients i 0 2 : ℝ) +
        2 * (candidatePanelCoefficients i 0 3 : ℝ) * y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (hasDerivAt_dividedCandidatePanel i hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  cas using hx

/-- Only the constant coefficient contributes to the third divided derivative. -/
theorem hasDerivAt_deriv_two_dividedCandidatePanel (i : Fin 8000) {x : ℝ}
    (hx : x ≠ 0) :
    HasDerivAt (deriv (deriv (dividedCandidatePanel i)))
      (-6 * (candidatePanelCoefficients i 0 0 : ℝ) / x ^ 4) x := by
  have heq : deriv (deriv (dividedCandidatePanel i)) =ᶠ[𝓝 x] (fun y : ℝ ↦
      2 * (candidatePanelCoefficients i 0 0 : ℝ) / y ^ 3 +
        2 * (candidatePanelCoefficients i 0 3 : ℝ)) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (hasDerivAt_deriv_dividedCandidatePanel i hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  cas using hx

/-- The reciprocal coefficient decreases in magnitude to the right of the panel boundary. -/
theorem abs_constant_div_pow_le_left (i : Fin 8000) {x : ℝ}
    (hx : referenceMesh.panelLeft i ≤ x) (hx0 : 0 < x) (k : ℕ) :
    |(candidatePanelCoefficients i 0 0 : ℝ) / x ^ k| ≤
      |(candidatePanelCoefficients i 0 0 : ℝ)| /
        ((i.val : ℝ) / 800) ^ k := by
  by_cases hi : i = 0
  · subst i
    rw [first_panel_coefficients]
    norm_num
  · have hi0 : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
    have hl : (0 : ℝ) < (i.val : ℝ) / 800 := by positivity
    change (i.val : ℝ) / 800 ≤ x at hx
    rw [abs_div, abs_of_pos (pow_pos hx0 _)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hl _)
      (pow_le_pow_left₀ hl.le hx _)

/-- The first divided derivative is at most `0.04` throughout the first 800 panels. -/
theorem abs_deriv_dividedCandidatePanel_le (i : Fin 800) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft (i.castAdd 7200))
      (referenceMesh.panelRight (i.castAdd 7200))) (hx0 : 0 < x) :
    |deriv (dividedCandidatePanel (i.castAdd 7200)) x| ≤ 1 / 25 := by
  rw [(hasDerivAt_dividedCandidatePanel _ hx0.ne').deriv]
  have hc := (Rat.cast_le (K := ℝ)).mpr (first_divided_coefficient_bound i)
  push_cast at hc
  have hd := abs_constant_div_pow_le_left (i.castAdd 7200) hx.1 hx0 2
  simp only [Fin.val_castAdd] at hd
  have hr : x ≤ (i.val + 1 : ℝ) / 800 := by
    simpa [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot] using hx.2
  calc
    _ ≤ |(candidatePanelCoefficients (i.castAdd 7200) 0 0 : ℝ) / x ^ 2| +
        |(candidatePanelCoefficients (i.castAdd 7200) 0 2 : ℝ)| +
        2 * |(candidatePanelCoefficients (i.castAdd 7200) 0 3 : ℝ)| * x := by
      have h := (abs_add_le
        (-(candidatePanelCoefficients (i.castAdd 7200) 0 0 : ℝ) / x ^ 2 +
          (candidatePanelCoefficients (i.castAdd 7200) 0 2 : ℝ))
        (2 * (candidatePanelCoefficients (i.castAdd 7200) 0 3 : ℝ) * x)).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      simpa only [neg_div, abs_neg, abs_mul, abs_of_pos hx0,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] using h
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left hr
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg
          (candidatePanelCoefficients (i.castAdd 7200) 0 3 : ℝ)))
      linarith

/-- The second divided derivative is at most `0.055` throughout the first 800 panels. -/
theorem abs_deriv_two_dividedCandidatePanel_le (i : Fin 800) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft (i.castAdd 7200))
      (referenceMesh.panelRight (i.castAdd 7200))) (hx0 : 0 < x) :
    |deriv (deriv (dividedCandidatePanel (i.castAdd 7200))) x| ≤ 11 / 200 := by
  rw [(hasDerivAt_deriv_dividedCandidatePanel _ hx0.ne').deriv]
  let j : Fin 4000 := ⟨i.val, lt_trans i.isLt (by decide)⟩
  have hj : j.castAdd 4000 = i.castAdd 7200 := Fin.ext rfl
  have hbound := (LeftDerivativeIntegral.coefficient_envelopes.1 j).2
  rw [hj] at hbound
  have hc := (Rat.cast_le (K := ℝ)).mpr hbound
  push_cast at hc
  have hd := abs_constant_div_pow_le_left (i.castAdd 7200) hx.1 hx0 3
  simp only [Fin.val_castAdd] at hd
  have h := abs_add_le
    (2 * (candidatePanelCoefficients (i.castAdd 7200) 0 0 : ℝ) / x ^ 3)
    (2 * (candidatePanelCoefficients (i.castAdd 7200) 0 3 : ℝ))
  simp only [mul_div_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  rw [mul_div_assoc] at hc ⊢
  linarith

/-- The third profile jet is at most `1/7` on the complete source interval `[0,2]`. -/
theorem abs_panel_third_le_one_seventh (i : Fin 1600) (x : ℝ) :
    |(Polynomial.derivative^[3]
      (profilePanel GlobalReplay.candidateSlopes (i.castAdd 6400))).eval x| ≤ 1 / 7 := by
  have he := candidatePanelCoefficients_sound 3 (i.castAdd 6400) 0 x
  norm_num [differentiateCubicCoefficients, Function.iterate_succ_apply',
    Fin.sum_univ_four] at he
  change |(profilePanel GlobalReplay.candidateSlopes
    (i.castAdd 6400)).derivative.derivative.derivative.eval x| ≤ 1 / 7
  rw [he, abs_mul, abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  let j : Fin 6400 := ⟨i.val, lt_trans i.isLt (by decide)⟩
  have hj : j.castAdd 1600 = i.castAdd 6400 := Fin.ext rfl
  have hbound := LeftDerivativeIntegral.coefficient_envelopes.2 j
  rw [hj] at hbound
  have hc := (Rat.cast_le (K := ℝ)).mpr hbound
  push_cast at hc
  linarith

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
