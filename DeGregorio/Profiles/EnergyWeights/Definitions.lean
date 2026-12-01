/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import DeGregorio.LinearStability.Weight
public import CAS.Continuum.Interval.Elementary.Exp

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PDE.Analysis.SpecialFunctions.Exponential.PolynomialBound
import CAS.CEGA
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Comparison weights and the smooth partition

The comparison weights of Chen, Hou and Huang give explicit lower bounds in the energy
argument. The origin and endpoint cutoffs form a smooth partition; we prove enclosures of their
values and derivatives for the transition estimates.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, the cutoffs of equation (4.6); supplementary material, equation (7.1)
  and Section 10.1, equations (10.1), (10.3) and (10.4).
-/

/-!
## Explicit comparison weights in the De Gregorio stability estimate

We define the comparison weights `φ₁`, `ψ₁` of (10.1) and the auxiliary weight `ξ₁` of
(10.3) in the supplementary material of Chen, Hou and Huang, and prove the first condition of
(10.4) in their Lemma 10.2 with `μ = 0.02` and `α₁ = 5.6`. Their MATLAB file
`Computer_aided_Materials/Lemma4_2.m` (reference [3] of their paper) checks the same inequality
after multiplication by `x⁶`; its comments cite it as (4.4) in Lemma 4.2 of the separately
numbered supplementary material.

The explicit comparison weights do not depend on the numerical profile. The
comparison `φ₁ ≤ φ` with the profile-dependent weight of (10.1) is
`MixedMoment.OriginFloor.comparisonPhi_le_weight`.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles

/-- The lower comparison weight `φ₁` from supplementary (10.1). -/
def comparisonPhi (x : ℝ) : ℝ :=
  (23 / 20) * (1 / x ^ 4 + 1 / (50 * x ^ 2))

/-- The lower comparison weight `ψ₁` from supplementary (10.1). -/
def comparisonPsi (x : ℝ) : ℝ :=
  (97 / 100) * (1 / x ^ 2 + 1 / 100)

/-- The auxiliary weight `ξ₁` from supplementary (10.3). -/
def interiorXi (x : ℝ) : ℝ :=
  1 / x ^ 3 + 1 / (80 * x)

/-- The derivative of the interior auxiliary weight away from its singular endpoint. -/
theorem hasDerivAt_interiorXi (x : ℝ) (hx : 0 < x) :
    HasDerivAt interiorXi (-(3 / x ^ 4) - 1 / (80 * x ^ 2)) x := by
  unfold interiorXi
  cas using hx.ne'

/-- The polynomial inequality obtained from the first condition in (10.4) using `t = x²`. -/
private theorem interior_weight_polynomial (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 100) :
    (1 + t / 80) ^ 2 ≤
      (1 / 50) * (28 / 5) * (97 / 100) *
        ((28 / 5) * (23 / 20) * (1 + t / 50) + 3 + t / 80) * (1 + t / 100) := by
  cega

/-- The first hypothesis of supplementary Lemma 10.2 on the interval `0 < x < 10`. -/
theorem interior_weight_condition (x : ℝ) (hx : 0 < x) (hxL : x < 10) :
    interiorXi x ^ 2 ≤
      (1 / 50) * ((28 / 5) * comparisonPhi x - deriv interiorXi x) *
        (28 / 5) * comparisonPsi x := by
  rw [(hasDerivAt_interiorXi x hx).deriv]
  have ht : x ^ 2 ∈ Set.Icc (0 : ℝ) 100 := by
    constructor
    · positivity
    · nlinarith
  have hpoly := interior_weight_polynomial (x ^ 2) ht
  have hscale :
      ((1 / 50) * ((28 / 5) * comparisonPhi x -
        (-(3 / x ^ 4) - 1 / (80 * x ^ 2))) * (28 / 5) * comparisonPsi x -
        interiorXi x ^ 2) * x ^ 6 =
      (1 / 50) * (28 / 5) * (97 / 100) *
        ((28 / 5) * (23 / 20) * (1 + x ^ 2 / 50) + 3 + x ^ 2 / 80) *
          (1 + x ^ 2 / 100) - (1 + x ^ 2 / 80) ^ 2 := by
    unfold comparisonPhi comparisonPsi interiorXi
    cas using hx.ne'
  have hnonneg := (mul_nonneg_iff_of_pos_right (pow_pos hx 6)).mp
    (show 0 ≤ ((1 / 50) * ((28 / 5) * comparisonPhi x -
        (-(3 / x ^ 4) - 1 / (80 * x ^ 2))) * (28 / 5) * comparisonPsi x -
        interiorXi x ^ 2) * x ^ 6 by
      rw [hscale]
      exact sub_nonneg.mpr hpoly)
  exact sub_nonneg.mp hnonneg

end DeGregorio.Profiles
end
end

/-!
## The paper's smooth partition between the origin and the support endpoint

The origin cutoff equals one through `x = 4` and zero from `x = 6`.
Between them, it is the logistic expression in supplementary equation (7.1).
Writing it with mathlib's `expNegInvGlue` proves smoothness across both joins
without substituting a singular expression at an endpoint.

The second cutoff is its complement. These fixed functions supply the
partition and regularity used in the profile weights.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles

/-- The paper's origin cutoff, expressed with smooth exponential gluing. -/
def originCutoff (x : ℝ) : ℝ :=
  expNegInvGlue (6 - x) / (expNegInvGlue (x - 4) + expNegInvGlue (6 - x))

/-- The complementary cutoff toward the support endpoint. -/
def rightCutoff (x : ℝ) : ℝ :=
  1 - originCutoff x

private theorem cutoff_denominator_pos (x : ℝ) :
    0 < expNegInvGlue (x - 4) + expNegInvGlue (6 - x) := by
  rcases lt_or_ge 4 x with hx | hx
  · exact add_pos_of_pos_of_nonneg
      (expNegInvGlue.pos_of_pos (sub_pos.mpr hx)) (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos (by linarith))

/-- The origin cutoff is smooth on the whole real line, including both joins. -/
theorem contDiff_originCutoff {n : ℕ∞} : ContDiff ℝ n originCutoff :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div
    ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).add
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)))
    (fun x ↦ (cutoff_denominator_pos x).ne')

/-- The complementary cutoff has the same global smoothness. -/
theorem contDiff_rightCutoff {n : ℕ∞} : ContDiff ℝ n rightCutoff :=
  contDiff_const.sub contDiff_originCutoff

/-- The origin part is unchanged to the left of the transition interval. -/
theorem originCutoff_eq_one {x : ℝ} (hx : x ≤ 4) : originCutoff x = 1 := by
  unfold originCutoff
  rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx), zero_add]
  exact div_self (expNegInvGlue.pos_of_pos (by linarith)).ne'

/-- The origin part vanishes to the right of the transition interval. -/
theorem originCutoff_eq_zero {x : ℝ} (hx : 6 ≤ x) : originCutoff x = 0 := by
  simp only [originCutoff, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx), zero_div]

/-- The right cutoff vanishes where the origin cutoff is one. -/
theorem rightCutoff_eq_zero {x : ℝ} (hx : x ≤ 4) : rightCutoff x = 0 := by
  rw [rightCutoff, originCutoff_eq_one hx, sub_self]

/-- The right cutoff is one beyond the transition interval. -/
theorem rightCutoff_eq_one {x : ℝ} (hx : 6 ≤ x) : rightCutoff x = 1 := by
  rw [rightCutoff, originCutoff_eq_zero hx, sub_zero]

/-- Both cutoffs sum to one at every point. -/
theorem originCutoff_add_rightCutoff (x : ℝ) :
    originCutoff x + rightCutoff x = 1 := by
  unfold rightCutoff
  ring

/-- The origin cutoff is nonnegative. -/
theorem originCutoff_nonneg (x : ℝ) : 0 ≤ originCutoff x :=
  div_nonneg (expNegInvGlue.nonneg _) (cutoff_denominator_pos x).le

/-- The origin cutoff never exceeds one. -/
theorem originCutoff_le_one (x : ℝ) : originCutoff x ≤ 1 := by
  apply (div_le_one (cutoff_denominator_pos x)).mpr
  exact le_add_of_nonneg_left (expNegInvGlue.nonneg _)

/-- The right cutoff is nonnegative. -/
theorem rightCutoff_nonneg (x : ℝ) : 0 ≤ rightCutoff x :=
  sub_nonneg.mpr (originCutoff_le_one x)

/-- The origin cutoff decreases through the transition. -/
theorem antitone_originCutoff : Antitone originCutoff := by
  intro x y hxy
  change expNegInvGlue (6 - y) / _ ≤ expNegInvGlue (6 - x) / _
  apply (div_le_div_iff₀ (cutoff_denominator_pos y) (cutoff_denominator_pos x)).mpr
  have hprod : expNegInvGlue (6 - y) * expNegInvGlue (x - 4) ≤
      expNegInvGlue (6 - x) * expNegInvGlue (y - 4) :=
    mul_le_mul
      (expNegInvGlue.monotone (by linarith))
      (expNegInvGlue.monotone (by linarith))
      (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  nlinarith

/-- On the open transition interval, the smooth definition is exactly the
exponential quotient printed in the paper. -/
theorem originCutoff_eq_logistic {x : ℝ} (hx : x ∈ Set.Ioo (4 : ℝ) 6) :
    originCutoff x =
      Real.exp (1 / (x - 4) + 1 / (x - 6)) /
        (1 + Real.exp (1 / (x - 4) + 1 / (x - 6))) := by
  have hfactor :
      Real.exp (1 / (x - 4) + 1 / (x - 6)) * Real.exp (-(x - 4)⁻¹) =
        Real.exp (-(6 - x)⁻¹) := by
    rw [← Real.exp_add]
    congr 1
    have hneg : x - 6 = -(6 - x) := by ring
    rw [hneg, one_div, one_div, inv_neg]
    ring
  have he : 0 < 1 + Real.exp (1 / (x - 4) + 1 / (x - 6)) :=
    add_pos zero_lt_one (Real.exp_pos _)
  unfold originCutoff
  simp only [expNegInvGlue, not_le.mpr (sub_pos.mpr hx.1),
    not_le.mpr (sub_pos.mpr hx.2), ite_false]
  apply (div_eq_div_iff
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne' he.ne').mpr
  nlinarith

end DeGregorio.Profiles
end
end

/-!
## Reducing the weight denominator to two polynomial signs

The paper's denominator blends an origin factor and an endpoint factor.
Each factor only matters where its cutoff is supported. Negativity of the
origin factor before `6` and of the endpoint factor after `4` therefore
suffices on the whole interval `(0,10)`. This separates the smooth cutoff
from the polynomial inequalities that a spline certificate can check.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles

open DeGregorio.LinearStability

/-- Negativity of each profile factor on its cutoff's support makes the
paper denominator negative throughout the profile interval. -/
theorem profileCombination_neg_of_factor_signs
    {f g : ℝ → ℝ}
    (hleft : ∀ x ∈ Set.Ioo (0 : ℝ) 6, originProfileFactor f g x < 0)
    (hright : ∀ x ∈ Set.Ioo (4 : ℝ) 10, rightProfileFactor 10 f g x < 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 10) :
    profileCombination 10 originCutoff rightCutoff f g x < 0 := by
  rcases le_or_gt x 4 with h₄ | h₄
  · simpa only [profileCombination, originCutoff_eq_one h₄,
      rightCutoff_eq_zero h₄, one_mul, zero_mul, add_zero] using
        hleft x ⟨hx.1, by linarith⟩
  rcases le_or_gt 6 x with h₆ | h₆
  · simpa only [profileCombination, originCutoff_eq_zero h₆,
      rightCutoff_eq_one h₆, one_mul, zero_mul, zero_add] using
        hright x ⟨h₄, hx.2⟩
  have hl := hleft x ⟨hx.1, h₆⟩
  have hr := hright x ⟨h₄, hx.2⟩
  by_cases hc : originCutoff x = 0
  · have hrc : rightCutoff x = 1 := by simp only [rightCutoff, hc, sub_zero]
    simpa only [profileCombination, hc, hrc, zero_mul, one_mul, zero_add] using hr
  · exact add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (lt_of_le_of_ne (originCutoff_nonneg x) (Ne.symm hc)) hl)
      (mul_nonpos_of_nonneg_of_nonpos (rightCutoff_nonneg x) hr.le)

end DeGregorio.Profiles
end
end

/-!
## Derivative bounds and enclosures for the smooth cutoff

The logistic identity bounds the cutoff derivative. An exponential enclosure
at a rational transition node bounds the cutoff value, and the same value
controls the derivative used in the weight calculation.
-/

/-!
## Derivative bounds for the canonical cutoff

The logistic formula expresses the magnitude of the derivative as a rational
factor divided by `2 + exp(s) + exp(-s)`. The first three nonnegative terms of
the hyperbolic-cosine series give polynomial bounds for that denominator.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open Set Filter
open scoped Topology

/-- The cutoff derivative is nonpositive everywhere, including at the joins. -/
theorem deriv_originCutoff_nonpos (x : ℝ) : deriv originCutoff x ≤ 0 :=
  antitone_originCutoff.deriv_nonpos

/-- The constant origin region has zero derivative, including its right join. -/
theorem deriv_originCutoff_eq_zero_of_le {x : ℝ} (hx : x ≤ 4) :
    deriv originCutoff x = 0 := by
  have hmax : IsLocalMax originCutoff x := Filter.Eventually.of_forall fun y ↦ by
    rw [originCutoff_eq_one hx]
    exact originCutoff_le_one y
  exact hmax.deriv_eq_zero

/-- The constant right region has zero derivative, including its left join. -/
theorem deriv_originCutoff_eq_zero_of_ge {x : ℝ} (hx : 6 ≤ x) :
    deriv originCutoff x = 0 := by
  have hmin : IsLocalMin originCutoff x := Filter.Eventually.of_forall fun y ↦ by
    rw [originCutoff_eq_zero hx]
    exact originCutoff_nonneg y
  exact hmin.deriv_eq_zero

private theorem logistic_derivative_identity (e z : ℝ) (he : 0 < e) :
    (e * -z * (1 + e) - e * (e * -z)) / (1 + e) ^ 2 =
      -z / (2 + e + e⁻¹) := by
  have he₀ : e ≠ 0 := he.ne'
  have he₁ : 1 + e ≠ 0 := ne_of_gt (by positivity)
  cas using (And.intro he₀ he₁)

/-- Inside the transition region the cutoff derivative has the logistic form. -/
theorem deriv_originCutoff_eq {x : ℝ} (hx : x ∈ Ioo (4 : ℝ) 6) :
    deriv originCutoff x =
      -(1 / (x - 4) ^ 2 + 1 / (x - 6) ^ 2) /
        (2 + Real.exp (1 / (x - 4) + 1 / (x - 6)) +
          Real.exp (-(1 / (x - 4) + 1 / (x - 6)))) := by
  have h₄ : x - 4 ≠ 0 := ne_of_gt (sub_pos.mpr hx.1)
  have h₆ : x - 6 ≠ 0 := ne_of_lt (sub_neg.mpr hx.2)
  let s := 1 / (x - 4) + 1 / (x - 6)
  have hs : HasDerivAt (fun y : ℝ ↦ 1 / (y - 4) + 1 / (y - 6))
      (-(1 / (x - 4) ^ 2 + 1 / (x - 6) ^ 2)) x := by
    cas using (And.intro h₄ h₆)
  have he : 1 + Real.exp s ≠ 0 := ne_of_gt (by positivity)
  have hd := hs.exp.div (hs.exp.const_add 1) he
  have hsame : originCutoff =ᶠ[𝓝 x]
      (fun y : ℝ ↦ Real.exp (1 / (y - 4) + 1 / (y - 6)) /
        (1 + Real.exp (1 / (y - 4) + 1 / (y - 6)))) :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦ originCutoff_eq_logistic hy
  rw [(hd.congr_of_eventuallyEq hsame).deriv]
  change _ = -(1 / (x - 4) ^ 2 + 1 / (x - 6) ^ 2) /
    (2 + Real.exp s + Real.exp (-s))
  rw [Real.exp_neg]
  exact logistic_derivative_identity _ _ (Real.exp_pos s)

private theorem cutoff_polynomial_identity (s v S b : ℝ)
    (hs : v ^ 2 * s ^ 2 = 4 * (1 - v)) (hS : v ^ 2 * S = 4 - 2 * v) :
    12 * v ^ 4 * (b * (4 + s ^ 2 + s ^ 4 / 12) - S) =
      b * (48 * v ^ 4 + 48 * (1 - v) * v ^ 2 + 16 * (1 - v) ^ 2) -
        12 * (4 - 2 * v) * v ^ 2 := by
  have hs₄ : v ^ 4 * s ^ 4 = 16 * (1 - v) ^ 2 := by
    calc
      v ^ 4 * s ^ 4 = (v ^ 2 * s ^ 2) ^ 2 := by cas
      _ = 16 * (1 - v) ^ 2 := by rw [hs]; cas
  calc
    _ = b * (48 * v ^ 4 + 12 * (v ^ 2 * s ^ 2) * v ^ 2 + v ^ 4 * s ^ 4) -
        12 * (v ^ 2 * S) * v ^ 2 := by cas
    _ = _ := by rw [hs, hs₄, hS]; cas

private theorem cutoff_deriv_le_of_polynomial {x b : ℝ} (hx : x ∈ Ioo (4 : ℝ) 6)
    (hb : 0 ≤ b)
    (hpoly : 0 ≤ b * (48 * ((x - 4) * (6 - x)) ^ 4 +
        48 * (1 - (x - 4) * (6 - x)) * ((x - 4) * (6 - x)) ^ 2 +
        16 * (1 - (x - 4) * (6 - x)) ^ 2) -
      12 * (4 - 2 * ((x - 4) * (6 - x))) * ((x - 4) * (6 - x)) ^ 2) :
    |deriv originCutoff x| ≤ b := by
  let s := 1 / (x - 4) + 1 / (x - 6)
  let v := (x - 4) * (6 - x)
  have h₄ : x - 4 ≠ 0 := ne_of_gt (sub_pos.mpr hx.1)
  have h₆ : x - 6 ≠ 0 := ne_of_lt (sub_neg.mpr hx.2)
  have hv : 0 < v := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have hs : v ^ 2 * s ^ 2 = 4 * (1 - v) := by
    dsimp [s, v]
    cas using (And.intro h₄ h₆)
  have hS : v ^ 2 * (1 / (x - 4) ^ 2 + 1 / (x - 6) ^ 2) = 4 - 2 * v := by
    dsimp [v]
    cas using (And.intro h₄ h₆)
  have hid : 12 * v ^ 4 *
      (b * (4 + s ^ 2 + s ^ 4 / 12) -
        (1 / (x - 4) ^ 2 + 1 / (x - 6) ^ 2)) =
      b * (48 * v ^ 4 + 48 * (1 - v) * v ^ 2 + 16 * (1 - v) ^ 2) -
        12 * (4 - 2 * v) * v ^ 2 :=
    cutoff_polynomial_identity s v _ b hs hS
  have hbound : 1 / (x - 4) ^ 2 + 1 / (x - 6) ^ 2 ≤
      b * (4 + s ^ 2 + s ^ 4 / 12) := by
    have hn : 0 ≤ 12 * v ^ 4 *
        (b * (4 + s ^ 2 + s ^ 4 / 12) -
          (1 / (x - 4) ^ 2 + 1 / (x - 6) ^ 2)) := hid.symm ▸ hpoly
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (by positivity))
  have hden : 0 < 2 + Real.exp s + Real.exp (-s) := by positivity
  rw [deriv_originCutoff_eq hx, abs_div, abs_neg, abs_of_nonneg (by positivity),
    abs_of_pos hden, div_le_iff₀ hden]
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (PDE.Analysis.four_add_sq_add_le_two_add_exp_add_exp_neg s) hb)

/-- The canonical smooth cutoff has derivative magnitude at most `4/5`. -/
theorem abs_deriv_originCutoff_le_four_fifths {x : ℝ} (hx : x ∈ Ioo (4 : ℝ) 6) :
    |deriv originCutoff x| ≤ 4 / 5 := by
  apply cutoff_deriv_le_of_polynomial hx (by norm_num)
  let v := (x - 4) * (6 - x)
  let w := v - 5 / 8
  have hv : 0 ≤ v := mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2.le)
  have hw : 0 ≤ (102 * w + 255 / 4) * w ^ 2 := by
    apply mul_nonneg _ (sq_nonneg _)
    dsimp [w]
    linarith
  have hid : (4 / 5 : ℝ) *
      (48 * v ^ 4 + 48 * (1 - v) * v ^ 2 + 16 * (1 - v) ^ 2) -
      12 * (4 - 2 * v) * v ^ 2 =
      (4 / 5) * (48 * w ^ 4 + (102 * w + 255 / 4) * w ^ 2 +
        (37 / 4) * w ^ 2 + (39 / 1024) * (16 * w - 1) ^ 2 + 465 / 1024) := by
    dsimp [w]
    cas
  change 0 ≤ (4 / 5 : ℝ) *
    (48 * v ^ 4 + 48 * (1 - v) * v ^ 2 + 16 * (1 - v) ^ 2) -
    12 * (4 - 2 * v) * v ^ 2
  rw [hid]
  positivity

/-- The derivative is at most `1/2` in the first fifth of the transition. -/
theorem abs_deriv_originCutoff_le_half {x : ℝ} (hx : x ∈ Ioo (4 : ℝ) 6)
    (hnear : x ≤ 21 / 5) : |deriv originCutoff x| ≤ 1 / 2 := by
  apply cutoff_deriv_le_of_polynomial hx (by norm_num)
  let v := (x - 4) * (6 - x)
  have hv : 0 ≤ v := mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2.le)
  have hvhi : v ≤ 9 / 25 := by
    dsimp [v]
    nlinarith [mul_nonneg (sub_nonneg.mpr hnear)
      (show 0 ≤ 29 / 5 - x by linarith)]
  have hvsq : v ^ 2 ≤ (9 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hv hvhi 2
  have hid : (1 / 2 : ℝ) *
      (48 * v ^ 4 + 48 * (1 - v) * v ^ 2 + 16 * (1 - v) ^ 2) -
      12 * (4 - 2 * v) * v ^ 2 =
      8 * (3 * v ^ 4 - 2 * v ^ 2 - 2 * v + 1) := by cas
  change 0 ≤ (1 / 2 : ℝ) *
    (48 * v ^ 4 + 48 * (1 - v) * v ^ 2 + 16 * (1 - v) ^ 2) -
    12 * (4 - 2 * v) * v ^ 2
  rw [hid]
  nlinarith [pow_nonneg hv 4]

end DeGregorio.Profiles.NonlinearWeightBounds
end
end

/-!
## Reusable enclosures for the smooth transition cutoff

The cutoff is a logistic function on `(4,6)`. An exponential enclosure at a
rational node gives a cutoff enclosure through two endpoint comparisons.
Its derivative can then be bounded from the cutoff value itself, so the
value and derivative calculations share the same exponential checks.
-/

@[expose] public section

namespace DeGregorio.Profiles

open Set CAS.Continuum RationalInterval

/-- The exponent in the logistic formula for the canonical origin cutoff. -/
def cutoffExponent (x : ℚ) : ℚ := 1 / (x - 4) + 1 / (x - 6)

/-- A finite check that transfers an exponential enclosure to a cutoff enclosure. -/
def CutoffEnclosureCheck (E I : RationalInterval) : Prop :=
  0 ≤ E.lo ∧ I.lo * (1 + E.lo) ≤ E.lo ∧ E.hi ≤ I.hi * (1 + E.hi)

instance (E I : RationalInterval) : Decidable (CutoffEnclosureCheck E I) := by
  unfold CutoffEnclosureCheck
  infer_instance

/-- Endpoint comparisons certify the smooth cutoff at a rational transition node. -/
theorem originCutoff_mem_of_exp_enclosure {x : ℚ} {E I : RationalInterval}
    (hx : (x : ℝ) ∈ Ioo (4 : ℝ) 6)
    (hE : E.MemReal (Real.exp (cutoffExponent x)))
    (hcheck : CutoffEnclosureCheck E I) :
    I.MemReal (originCutoff x) := by
  have h0 : (0 : ℝ) ≤ E.lo := by exact_mod_cast hcheck.1
  have hl : (I.lo : ℝ) * (1 + E.lo) ≤ E.lo := by exact_mod_cast hcheck.2.1
  have hu : (E.hi : ℝ) ≤ I.hi * (1 + E.hi) := by exact_mod_cast hcheck.2.2
  have hdl : (0 : ℝ) < 1 + E.lo := by linarith
  have hdu : (0 : ℝ) < 1 + E.hi := by linarith [hE.1, hE.2]
  have hde : 0 < 1 + Real.exp (cutoffExponent x) := by positivity
  have hlo : (I.lo : ℝ) ≤
      Real.exp (cutoffExponent x) / (1 + Real.exp (cutoffExponent x)) := by
    apply ((le_div_iff₀ hdl).mpr hl).trans
    apply (div_le_div_iff₀ hdl hde).mpr
    nlinarith [hE.1]
  have hhi : Real.exp (cutoffExponent x) / (1 + Real.exp (cutoffExponent x)) ≤
      (I.hi : ℝ) := by
    apply le_trans _ ((div_le_iff₀ hdu).mpr hu)
    apply (div_le_div_iff₀ hde hdu).mpr
    nlinarith [hE.2]
  rw [originCutoff_eq_logistic hx]
  simpa only [MemReal, cutoffExponent, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] using And.intro hlo hhi

/-- The logistic derivative uses the same cutoff value as the weight calculation. -/
theorem deriv_originCutoff_eq_mul {x : ℝ} (hx : x ∈ Ioo (4 : ℝ) 6) :
    deriv originCutoff x =
      -(originCutoff x * (1 - originCutoff x)) *
        (1 / (x - 4) ^ 2 + 1 / (x - 6) ^ 2) := by
  rw [NonlinearWeightBounds.deriv_originCutoff_eq hx, originCutoff_eq_logistic hx]
  rw [Real.exp_neg]
  have he := Real.exp_pos (1 / (x - 4) + 1 / (x - 6))
  have hd : 2 + Real.exp (1 / (x - 4) + 1 / (x - 6)) +
      (Real.exp (1 / (x - 4) + 1 / (x - 6)))⁻¹ ≠ 0 := by positivity
  cas

end DeGregorio.Profiles
end
