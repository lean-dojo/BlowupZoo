/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Norms
public import DeGregorio.Profiles.Approximation.Error

/-!
# Third-jet bounds for the refined comparison

The candidate's third jet is constant on each panel. An integer check bounds
the part of the source separated from the support endpoint. The canonical
third jet differs by at most twelve slope errors divided by the squared
panel width; no continuity of the candidate's second jet is asserted.
-/

@[expose] public section

open PDE.Analysis CAS.Splines DeGregorio.Profiles Polynomial
open DeGregorio.Certificates.Residual
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
open DeGregorio.Certificates.Residual.Convolution
open scoped Polynomial

namespace DeGregorio.Stability.Refined.Canonical

/-- The exact integer inequality bounding a constant cubic third derivative. -/
def thirdJetIntegerCheck (n : ℤ) (d : ℕ) : Bool :=
  decide (12 * |n| ≤ (d : ℤ))

private theorem thirdJetIntegerCheck_sound (n : ℤ) (d : ℕ)
    (h : thirdJetIntegerCheck n d = true) : 12 * |n| ≤ (d : ℤ) :=
  of_decide_eq_true h

/-- Integer verification of the bound `|f'''| ≤ 1/2` on one candidate source panel. -/
def thirdJetBoundCheck (i : ℕ) : Bool :=
  thirdJetIntegerCheck (sourceNumerator 3 i) sourceDenominator

noncomputable section

/-- The checked integer inequality bounds the whole constant third jet. -/
theorem abs_candidate_third_jet_le_half (i : Fin 8000)
    (hi : thirdJetBoundCheck i.val = true) (x : ℝ) :
    |(profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative.eval x| ≤
      1 / 2 := by
  have h : 12 * |sourceNumerator 3 i.val| ≤ (sourceDenominator : ℤ) :=
    thirdJetIntegerCheck_sound _ _ hi
  have hr : 12 * |(sourceNumerator 3 i.val : ℝ)| ≤ (sourceDenominator : ℝ) := by
    exact_mod_cast h
  rw [ThirdSource.third_jet_eval, ThirdSource.candidateCenteredCoefficients_three,
    Matrix.cons_val_zero, sourceNumerator_eq]
  push_cast
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6),
    abs_of_pos (by norm_num [sourceDenominator, GlobalReplay.denominator] :
      (0 : ℝ) < sourceDenominator)]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by norm_num [sourceDenominator, GlobalReplay.denominator] :
    (0 : ℝ) < sourceDenominator)).mpr
  linarith

/-- The canonical third jet is uniformly close to the rational candidate on every panel. -/
theorem abs_third_jet_error_le (i : Fin 8000) (x : ℝ) :
    |(profilePanel exactSlopes i).derivative.derivative.derivative.eval x -
      (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative.eval x| ≤
      1 / 10 ^ 8 := by
  have h₀ := Approximation.abs_slope_error_le i.castSucc
  have h₁ := Approximation.abs_slope_error_le i.succ
  have heq :
      (profilePanel exactSlopes i).derivative.derivative.derivative.eval x -
        (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative.eval x =
      3840000 * ((exactSlopes i.castSucc - GlobalReplay.candidateSlopes i.castSucc) +
        (exactSlopes i.succ - GlobalReplay.candidateSlopes i.succ)) := by
    simp only [profilePanel, HermiteData.polynomialData, referenceMesh_panel_width,
      Approximation.hermitePolynomial_third_jet, referenceInput]
    cas
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3840000)]
  have hsum := (abs_add_le _ _).trans (add_le_add h₀ h₁)
  have h := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 3840000)
  apply h.trans
  norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator]

end

end DeGregorio.Stability.Refined.Canonical
