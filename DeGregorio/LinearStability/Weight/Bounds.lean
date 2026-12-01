/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Coercivity
public import DeGregorio.LinearStability.Estimates.HigherOrder
import CAS.ExactTactic

/-!
# Endpoint comparisons for the Chen–Hou–Huang weights

These estimates use the weights in (4.6) and (4.37), with `L = 10`,
`e = 1/200`, and `f = 1/250`. The profile and cutoff functions are arbitrary.
Linear lower bounds for the negative profile and its weighted denominator
imply the endpoint upper comparisons required by smooth initialization.
The profile and denominator margins are hypotheses.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, equation (4.6), and Section 4.4, equation (4.37).
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.LinearStability

/-- The numerator of (4.6), after canceling one endpoint pole, has this exact
rational bound on the right half of the support. -/
private theorem neg_singularKernel_mul_sub_le {x : ℝ} (hx : 5 ≤ x) (hxL : x < 10) :
    -singularKernel 10 (1 / 200) (1 / 250) x * (10 - x) ≤ 49 / 1000 := by
  have hxpos : 0 < x := by linarith
  have hgap : 0 < 10 - x := sub_pos.mpr hxL
  have hxne := hxpos.ne'
  have hsum : 0 < 10 + x := by positivity
  have hden : (10 : ℝ) ^ 2 - x ^ 2 ≠ 0 := by nlinarith
  have hcube : (5 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
  have hfirst : (10 - x) / x ^ 3 ≤ 1 / 25 := by
    apply (div_le_iff₀ (pow_pos hxpos 3)).mpr
    linarith
  have hsecond : (10 - x) / x ≤ 1 := by
    apply (div_le_iff₀ hxpos).mpr
    linarith
  have hthird : 2 * x / (10 + x) ≤ 1 := by
    apply (div_le_iff₀ hsum).mpr
    linarith
  have heq : -singularKernel 10 (1 / 200) (1 / 250) x * (10 - x) =
      (10 - x) / x ^ 3 + (1 / 200) * ((10 - x) / x) +
        (1 / 250) * (2 * x / (10 + x)) := by
    unfold singularKernel
    simp only [zpow_neg, zpow_ofNat, pow_one]
    cas
  rw [heq]
  linarith

/-- Linear nondegeneracy of the profile denominator gives the squared
endpoint pole allowed by the flattening estimate. -/
theorem energyWeight_le_endpoint {chiOrigin chiRight omegaBar omegaBarX : ℝ → ℝ}
    {x d : ℝ} (hx : 5 ≤ x) (hxL : x < 10) (hd : 0 < d)
    (hden : d * (10 - x) ≤
      -profileCombination 10 chiOrigin chiRight omegaBar omegaBarX x) :
    energyWeight 10 (1 / 200) (1 / 250) chiOrigin chiRight omegaBar omegaBarX x ≤
      (49 / (1000 * d)) / (10 - x) ^ 2 := by
  have hgap : 0 < 10 - x := sub_pos.mpr hxL
  have hD : 0 < -profileCombination 10 chiOrigin chiRight omegaBar omegaBarX x :=
    (mul_pos hd hgap).trans_le hden
  have hK : 0 ≤ -singularKernel 10 (1 / 200) (1 / 250) x :=
    (neg_pos.mpr (singularKernel_neg ⟨by linarith, hxL⟩)).le
  have hratio := div_le_div_of_nonneg_left hK (mul_pos hd hgap) hden
  have hn := neg_singularKernel_mul_sub_le hx hxL
  have hscaled : -singularKernel 10 (1 / 200) (1 / 250) x / (d * (10 - x)) ≤
      (49 / (1000 * d)) / (10 - x) ^ 2 := by
    apply (div_le_iff₀ (mul_pos hd hgap)).mpr
    apply (mul_le_mul_iff_left₀ hgap).mp
    calc
      _ ≤ 49 / 1000 := hn
      _ = _ := by cas
  have heq : energyWeight 10 (1 / 200) (1 / 250)
      chiOrigin chiRight omegaBar omegaBarX x =
      -singularKernel 10 (1 / 200) (1 / 250) x /
        -profileCombination 10 chiOrigin chiRight omegaBar omegaBarX x := by
    unfold energyWeight
    simp only [div_eq_mul_inv, inv_neg, mul_neg, neg_mul, neg_neg]
  exact heq.le.trans (hratio.trans hscaled)

/-- A linear lower bound for the negative profile cancels the vanishing numerator
in (4.37). A nonzero backward endpoint slope is compatible with this bound. -/
theorem derivativeEnergyWeight_le_endpoint {omegaBar : ℝ → ℝ} {x k : ℝ}
    (hx : 5 ≤ x) (hxL : x < 10) (hk : 0 < k)
    (hprofile : k * (10 - x) ≤ -omegaBar x) :
    derivativeEnergyWeight 10 omegaBar x ≤ 3 / (100 * k) := by
  have hxpos : 0 < x := by linarith
  have hgap : 0 < 10 - x := sub_pos.mpr hxL
  have hF : 0 < -omegaBar x := (mul_pos hk hgap).trans_le hprofile
  have hxne := hxpos.ne'
  have hkne := hk.ne'
  have hgne := hgap.ne'
  have heq : derivativeEnergyWeight 10 omegaBar x =
      ((10 - x) * ((10 + x) / (100 * x))) / -omegaBar x := by
    unfold derivativeEnergyWeight
    cas
  have hratio := div_le_div_of_nonneg_left
    (show 0 ≤ (10 - x) * ((10 + x) / (100 * x)) by positivity)
    (mul_pos hk hgap) hprofile
  rw [heq]
  refine hratio.trans ?_
  have hcancel : (10 - x) * ((10 + x) / (100 * x)) / (k * (10 - x)) =
      (10 + x) / (100 * x * k) := by cas
  rw [hcancel]
  apply (div_le_iff₀ (by positivity : 0 < 100 * x * k)).mpr
  have hright : 3 / (100 * k) * (100 * x * k) = 3 * x := by cas
  rw [hright]
  linarith

end DeGregorio.LinearStability
