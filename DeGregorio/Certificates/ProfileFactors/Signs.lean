/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.ProfileFactors.Checks
public import DeGregorio.Certificates.ProfileFactors.Soundness
public import DeGregorio.Certificates.SlopeResidual.InteriorControl
public import DeGregorio.Profiles.Reconstruction.Signs
public import DeGregorio.Profiles.EnergyWeights.Definitions

/-!
# Certified profile and weight signs

All 19200 Bernstein controls for the origin region and all 19200 controls for
the right region are checked against the stored candidate slopes, including
the globally certified error allowance `5/2^55`.

Consequently, the two profile factors of equation (4.6) of Chen, Hou and Huang are strictly
negative on `(0,6)` and `(4,10)`, respectively, for `interpolatedProfile exactSlopes`.
The profile uses the endpoint-normalized, thirty-sweep values and the exact
mixed-boundary spline on the rational mesh, not the original MATLAB spline on
its rounded mesh.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, the two profile factors in the denominator of the weight (4.6).
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Profiles

open GlobalReplay

/-- The origin factor from equation (4.6) is negative throughout its active cutoff region. -/
private theorem originProfileFactor_exactSlopes_neg {x : ℝ} (hx : x ∈ Ioo 0 6) :
    _root_.DeGregorio.LinearStability.originProfileFactor
      (interpolatedProfile exactSlopes) (deriv (interpolatedProfile exactSlopes)) x < 0 := by
  have hcontrol : FactorControlBounds (1 / 5) 0 0 4800
      candidateSlopes (GlobalReplay.slopeError) := by
    simpa using FactorCertificate.factorControlBounds_of_integer 5 0 (by decide)
      0 4800 FactorCertificate.all_origin_factor_panels
  have h := factor_interpolatedProfile_neg_of_candidate (1 / 5) 0 0 4800
    (by norm_num) (by norm_num) candidateSlopes global_slope_error
    hcontrol (x := x) (by norm_num; exact hx)
  simpa only [_root_.DeGregorio.LinearStability.originProfileFactor, sub_zero] using h

/-- The right factor from equation (4.6) is negative throughout its active cutoff region. -/
private theorem rightProfileFactor_exactSlopes_neg {x : ℝ} (hx : x ∈ Ioo 4 10) :
    _root_.DeGregorio.LinearStability.rightProfileFactor 10
      (interpolatedProfile exactSlopes) (deriv (interpolatedProfile exactSlopes)) x < 0 := by
  have hcontrol : FactorControlBounds (1 / 3) 10 3200 8000
      candidateSlopes (GlobalReplay.slopeError) := by
    convert FactorCertificate.factorControlBounds_of_integer 3 8000 (by decide)
      3200 8000 FactorCertificate.all_right_factor_panels using 1
    norm_num
  exact factor_interpolatedProfile_neg_of_candidate (1 / 3) 10 3200 8000
    (by norm_num) (by norm_num) candidateSlopes global_slope_error
    hcontrol (x := x) (by norm_num; exact hx)

/-- The canonical interpolant is strictly negative throughout its positive support. -/
theorem interpolatedProfile_exactSlopes_neg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 10) :
    interpolatedProfile exactSlopes x < 0 := by
  apply interpolatedProfile_exactSlopes_neg_of_slope_bounds _ _ hx
  · intro i hi hlast
    simp only [Fin.ne_iff_vne, Fin.val_last] at hlast
    exact interior_values_negative i (by omega)
  · intro i hi hlast
    simp only [Fin.ne_iff_vne, Fin.val_last] at hlast
    exact interior_exact_slope_control i (by omega)

/-- The weight denominator is strictly negative throughout the positive support. -/
theorem profileCombination_exactSlopes_neg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 10) :
    _root_.DeGregorio.LinearStability.profileCombination 10 originCutoff rightCutoff
      (interpolatedProfile exactSlopes) (deriv (interpolatedProfile exactSlopes)) x < 0 := by
  exact profileCombination_neg_of_factor_signs
    (fun _ h ↦ originProfileFactor_exactSlopes_neg h)
    (fun _ h ↦ rightProfileFactor_exactSlopes_neg h) hx

end DeGregorio.Profiles
