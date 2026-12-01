/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.EnergyWeights.Definitions
public import Mathlib.Analysis.Calculus.MeanValue
import PDE.Analysis.SpecialFunctions.Exponential.PolynomialBound
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Inputs

/-!
# Rational envelopes for the cutoff values

The global derivative bound `4/5` makes the cutoff Lipschitz, so its exact
values at four and six give linear envelopes. These piecewise linear envelopes
avoid evaluating exponentials in each reserve cell.
-/

@[expose] public section

noncomputable section

open Set DeGregorio.Profiles
open DeGregorio.Profiles.NonlinearWeightBounds

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition

/-- The transition derivative bound extends across both constant plateaus. -/
theorem abs_deriv_cutoff_le (x : ℝ) : |deriv originCutoff x| ≤ 4 / 5 := by
  by_cases h4 : x ≤ 4
  · rw [deriv_originCutoff_eq_zero_of_le h4]
    norm_num
  by_cases h6 : 6 ≤ x
  · rw [deriv_originCutoff_eq_zero_of_ge h6]
    norm_num
  exact abs_deriv_originCutoff_le_four_fifths ⟨lt_of_not_ge h4, lt_of_not_ge h6⟩

/-- The canonical cutoff is globally Lipschitz with the proved constant `4/5`. -/
private theorem cutoff_lipschitz : LipschitzWith (4 / 5 : NNReal) originCutoff := by
  apply lipschitzWith_of_nnNorm_deriv_le
    ((contDiff_originCutoff (n := 1)).differentiable one_ne_zero)
  intro x
  exact_mod_cast (show ‖deriv originCutoff x‖ ≤ (4 / 5 : ℝ) by
    simpa only [Real.norm_eq_abs] using abs_deriv_cutoff_le x)

/-- A linear lower envelope based at the left join. -/
private theorem one_sub_le_cutoff {x : ℝ} (hx : 4 ≤ x) :
    1 - (4 / 5) * (x - 4) ≤ originCutoff x := by
  have h := cutoff_lipschitz.dist_le_mul x 4
  rw [originCutoff_eq_one (x := 4) (by norm_num)] at h
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_ofNat,
    abs_of_nonneg (sub_nonneg.mpr hx)] at h
  linarith [(abs_le.mp h).1]

/-- A linear upper envelope based at the right join. -/
private theorem cutoff_le_right_distance {x : ℝ} (hx : x ≤ 6) :
    originCutoff x ≤ (4 / 5) * (6 - x) := by
  have h := cutoff_lipschitz.dist_le_mul x 6
  rw [originCutoff_eq_zero (x := 6) (by norm_num)] at h
  simpa only [Real.dist_eq, NNReal.coe_div, NNReal.coe_ofNat, sub_zero,
    abs_of_nonneg (originCutoff_nonneg x), abs_of_nonpos (sub_nonpos.mpr hx),
    neg_sub] using h

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition
end
end

/-!
# A rational cutoff derivative bound that vanishes at both joins

The first three terms of the hyperbolic-cosine series give a rational
majorant in `v = (x-4)(6-x)`. Multiplying out the reciprocal powers removes
the singularities of the logistic formula. This retains the small cutoff
derivative needed by reserve cells close to four and six.
-/

@[expose] public section

noncomputable section

open Set DeGregorio.Profiles
open DeGregorio.Profiles.NonlinearWeightBounds

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition

/-- Numerator of the desingularized logistic derivative majorant. -/
def derivativeNumerator (v : ℝ) : ℝ := 12 * (4 - 2 * v) * v ^ 2

/-- Positive denominator obtained from the first three hyperbolic-cosine terms. -/
def derivativeDenominator (v : ℝ) : ℝ :=
  48 * v ^ 4 + 48 * (1 - v) * v ^ 2 + 16 * (1 - v) ^ 2

private theorem denominator_identity (s v : ℝ)
    (hs : v ^ 2 * s ^ 2 = 4 * (1 - v)) :
    derivativeDenominator v = 12 * v ^ 4 * (4 + s ^ 2 + s ^ 4 / 12) := by
  have hs4 : v ^ 4 * s ^ 4 = 16 * (1 - v) ^ 2 := by
    calc
      _ = (v ^ 2 * s ^ 2) ^ 2 := by cas
      _ = _ := by rw [hs]; cas
  calc
    derivativeDenominator v =
        48 * v ^ 4 + 12 * (v ^ 2 * s ^ 2) * v ^ 2 + v ^ 4 * s ^ 4 := by
      rw [hs, hs4]
      unfold derivativeDenominator
      cas
    _ = _ := by cas

private theorem numerator_identity (v S : ℝ) (hS : v ^ 2 * S = 4 - 2 * v) :
    derivativeNumerator v = 12 * v ^ 4 * S := by
  unfold derivativeNumerator
  rw [← hS]
  cas

private theorem interior_bound {x : ℝ} (hx : x ∈ Ioo (4 : ℝ) 6) :
    |deriv originCutoff x| ≤
      derivativeNumerator ((x - 4) * (6 - x)) /
        derivativeDenominator ((x - 4) * (6 - x)) := by
  let s := 1 / (x - 4) + 1 / (x - 6)
  let v := (x - 4) * (6 - x)
  let S := 1 / (x - 4) ^ 2 + 1 / (x - 6) ^ 2
  have h4 : x - 4 ≠ 0 := (sub_pos.mpr hx.1).ne'
  have h6 : x - 6 ≠ 0 := (sub_neg.mpr hx.2).ne
  have hv : 0 < v := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have hs : v ^ 2 * s ^ 2 = 4 * (1 - v) := by
    dsimp [s, v]
    cas
  have hS : v ^ 2 * S = 4 - 2 * v := by
    dsimp [S, v]
    cas
  have hcancel : derivativeNumerator v / derivativeDenominator v =
      S / (4 + s ^ 2 + s ^ 4 / 12) := by
    rw [numerator_identity v S hS, denominator_identity s v hs]
    exact mul_div_mul_left _ _ (by positivity : 12 * v ^ 4 ≠ 0)
  change |deriv originCutoff x| ≤ derivativeNumerator v / derivativeDenominator v
  rw [hcancel, deriv_originCutoff_eq hx, abs_div, abs_neg]
  change |S| / |2 + Real.exp s + Real.exp (-s)| ≤ S / (4 + s ^ 2 + s ^ 4 / 12)
  rw [abs_of_nonneg (by dsimp [S]; positivity), abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by dsimp [S]; positivity)
    (by positivity) (PDE.Analysis.four_add_sq_add_le_two_add_exp_add_exp_neg s)

/-- A certified rational derivative bound on the entire closed transition region. -/
private theorem abs_deriv_cutoff_le_rational {x : ℝ} (hx : x ∈ Icc (4 : ℝ) 6) :
    |deriv originCutoff x| ≤
      derivativeNumerator ((x - 4) * (6 - x)) /
        derivativeDenominator ((x - 4) * (6 - x)) := by
  rcases eq_or_lt_of_le hx.1 with h4 | h4
  · subst x
    rw [deriv_originCutoff_eq_zero_of_le (by norm_num)]
    norm_num [derivativeNumerator, derivativeDenominator]
  rcases eq_or_lt_of_le hx.2 with h6 | h6
  · subst x
    rw [deriv_originCutoff_eq_zero_of_ge (by norm_num)]
    norm_num [derivativeNumerator, derivativeDenominator]
  exact interior_bound ⟨h4, h6⟩

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition
end
end

/-!
# Sound cutoff ranges on closed transition cells

The range proof combines the bounds `0 ≤ originCutoff ≤ 1`, the endpoint
Lipschitz envelopes, and the desingularized rational derivative majorant. The
finite computation only needs to check positivity of the polynomial denominator.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles
open DeGregorio.Profiles.NonlinearWeightBounds

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition

/-- The linear cutoff enclosure contains the value throughout the cell. -/
theorem cutoff_sound {s : Inputs} {x : ℝ} (hx : s.x.MemReal x)
    (hr : x ∈ Icc (4 : ℝ) 6) : (cutoff s).MemReal (originCutoff x) := by
  simp only [cutoff, MemReal, Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
  constructor
  · refine max_le (originCutoff_nonneg x) ?_
    linarith [(one_sub_le_cutoff hr.1), hx.2]
  · apply le_max_of_le_right
    refine le_min (originCutoff_le_one x) ?_
    linarith [(cutoff_le_right_distance hr.2), hx.1]

/-- The polynomial coordinate range includes every point of the cell. -/
private theorem transitionCoordinate_sound {s : Inputs} {x : ℝ} (hx : s.x.MemReal x) :
    (transitionCoordinate s).MemReal ((x - 4) * (6 - x)) := by
  simpa only [transitionCoordinate, Rat.cast_ofNat] using
    mul_sound (sub_sound hx (memReal_const 4)) (sub_sound (memReal_const 6) hx)

/-- Interval arithmetic encloses the derivative majorant numerator. -/
private theorem cutoffNumerator_sound {s : Inputs} {x : ℝ} (hx : s.x.MemReal x) :
    (cutoffNumerator s).MemReal (derivativeNumerator ((x - 4) * (6 - x))) := by
  have hv := transitionCoordinate_sound hx
  simpa only [cutoffNumerator, derivativeNumerator, Rat.cast_ofNat] using
    mul_sound
      (mul_sound (memReal_const 12)
        (sub_sound (memReal_const 4) (mul_sound (memReal_const 2) hv)))
      (powNat_sound hv 2)

/-- Interval arithmetic encloses the derivative majorant denominator. -/
private theorem cutoffDenominator_sound {s : Inputs} {x : ℝ} (hx : s.x.MemReal x) :
    (cutoffDenominator s).MemReal (derivativeDenominator ((x - 4) * (6 - x))) := by
  have hv := transitionCoordinate_sound hx
  have hc := sub_sound (memReal_const 1) hv
  simpa only [cutoffDenominator, derivativeDenominator, Rat.cast_ofNat,
    Rat.cast_one] using
    add_sound
      (add_sound (mul_sound (memReal_const 48) (powNat_sound hv 4))
        (mul_sound (mul_sound (memReal_const 48) hc) (powNat_sound hv 2)))
      (mul_sound (memReal_const 16) (powNat_sound hc 2))

/-- A checked denominator turns the rational majorant into a derivative enclosure. -/
theorem cutoffDerivative_sound {s : Inputs} {x : ℝ} (hx : s.x.MemReal x)
    (hr : x ∈ Icc (4 : ℝ) 6) (hden : 0 < (cutoffDenominator s).lo) :
    (cutoffDerivative s).MemReal (deriv originCutoff x) := by
  have hq := divPositiveOrZero_sound hden (cutoffNumerator_sound hx) (cutoffDenominator_sound hx)
  have habs : |deriv originCutoff x| ≤ (cutoffDerivativeCap s : ℝ) := by
    simp only [cutoffDerivativeCap, Rat.cast_max, Rat.cast_min, Rat.cast_zero,
      Rat.cast_div, Rat.cast_ofNat]
    exact le_max_of_le_right
      (le_min (abs_deriv_cutoff_le x) ((abs_deriv_cutoff_le_rational hr).trans hq.2))
  exact ⟨by simpa only [cutoffDerivative, Rat.cast_neg] using (abs_le.mp habs).1,
    by simpa only [cutoffDerivative, Rat.cast_zero] using deriv_originCutoff_nonpos x⟩

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition
end
end
