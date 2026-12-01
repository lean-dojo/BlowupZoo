/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.CorrelationTable
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.ProfileLipschitz
public import DeGregorio.Certificates.Residual.Panels.ThirdDerivative
public import DeGregorio.Certificates.Residual.Quadrature.WeightedLogConvolution

/-!
# The weighted third-source modulus

The checked correlation `|P P'''| ≤ 0.28`, the first-jet bound `1.002`,
and third-jet L¹ mass `1.63` control the source part of the second residual
derivative uniformly on all target cells. Boundary logarithms in the third
velocity derivative are kept separate.
-/

@[expose] public section

noncomputable section

open Set DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource

/-- The profile-weighted third-source displacement is at most `0.01175` on a half cell. -/
theorem abs_profile_mul_thirdSource_sub_le {x m : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 10) (hm : m ∈ Icc (0 : ℝ) 10)
    (hxm : |x - m| ≤ 1 / 1600) :
    |interpolatedProfile GlobalReplay.candidateSlopes x *
      (velocityThirdSource GlobalReplay.candidateSlopes x -
        velocityThirdSource GlobalReplay.candidateSlopes m)| ≤ 47 / 4000 := by
  have h := abs_weighted_reflectedPolynomialLogSum_sub_le_half_cell
    (fun i ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative)
    (interpolatedProfile GlobalReplay.candidateSlopes)
    (odd_interpolatedProfile GlobalReplay.candidateSlopes)
    (s := 1) (K := 501 / 500) (M := 7 / 25) (R := 168) (L := 163 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx hm hxm
    (fun i y hy ↦ by
      rw [interpolatedProfile_eq_panel GlobalReplay.candidateSlopes i hy]
      exact CorrelationTable.abs_panel_mul_third_le i hy)
    (fun i y _ ↦ by rw [third_jet_eval]; exact coefficient_le 0 i)
    (fun _ ha _ hb ↦ abs_profile_sub_le ha hb) sum_integral_abs_third_jet_le
  simp only [reflectedPolynomialLogSum, one_mul, velocityThirdSource] at h ⊢
  norm_num at h ⊢
  linarith

end DeGregorio.Certificates.Residual.Convolution.ThirdSource
