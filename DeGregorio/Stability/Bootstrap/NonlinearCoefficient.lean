/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.Derivative
public import DeGregorio.Profiles.NonlinearWeightBounds.Transition
public import DeGregorio.Stability.EvolvedSpatial.NonlinearEnergy
public import DeGregorio.LinearStability.Estimates.SpatialNonlinear

/-!
# Canonical nonlinear weight bounds

The certified profile supplies logarithmic constant four and cross-weight
constant `7/4`, including the slope error. These bounds justify the nonlinear
transport domains used along the evolved solution.

For the cubic estimate, the comparisons with `ψ₁` bound the cross coefficient
`Z₃` in terms of the local vorticity envelope. The spatial argument uses this
pointwise estimate before integrating the production density.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Lemma 10.1, the comparison `ψ ≥ ψ₁` of (10.1), and Section 10.2,
  the coefficient `Z₃` of (10.20).
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio.LinearStability Profiles Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- The fixed profile supplies logarithmic constant four and cross constant `7/4`. -/
def canonicalNonlinearWeightCertificate : NonlinearWeightCertificate where
  logBound := 4
  crossBound := 7 / 4
  logBound_nonneg := by norm_num
  crossBound_nonneg := by norm_num
  vorticity_log := fun _ hx ↦ logBound_energyWeight_exactSlopes_four hx
  derivative_log := fun _ hx ↦ (logBound_derivativeEnergyWeight_exactSlopes_three hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 4)
      (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)).le)
  cross_bound := fun _ hx ↦ abs_mul_sqrt_derivativeEnergyWeight_exactSlopes_le hx

/-- The canonical weights bound `Z₃` in terms of its local vorticity envelope `K`
and the spatial factor from `ψ₁`. -/
theorem spatialCrossCoefficient_canonical_le {x b K : ℝ}
    (hx : x ∈ Ioo 0 10) (hb : 0 < b) :
    spatialCrossCoefficient b K (ψ x) (comparisonPsi x) ≤
      b + (1225 / 1552 : ℝ) * K ^ 2 / (b * (1 + x ^ 2 / 100)) := by
  have hψ : 0 < ψ x := derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)
  have hw : 0 < comparisonPsi x := by unfold comparisonPsi; positivity
  have hfirst : b * comparisonPsi x / ψ x ≤ b := by
    apply (div_le_iff₀ hψ).mpr
    exact mul_le_mul_of_nonneg_left
      (comparisonPsi_le_derivativeEnergyWeight_exactSlopes hx) hb.le
  have hratio := mul_le_mul_of_nonneg_left
    (derivativeEnergyWeight_div_comparisonPsi_exactSlopes_le hx)
    (show 0 ≤ K ^ 2 / (4 * b) by positivity)
  have hsecond : K ^ 2 * ψ x / (4 * b * comparisonPsi x) ≤
      (1225 / 1552 : ℝ) * K ^ 2 / (b * (1 + x ^ 2 / 100)) := by
    convert hratio using 1 <;> cas
  exact add_le_add hfirst hsecond

end DeGregorio.Stability.EvolvedSpatial
