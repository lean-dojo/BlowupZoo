/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Continuum.Interval.Rational.Arithmetic
public import CAS.CEGA
public meta import CAS.Continuum.Interval.Rational.Arithmetic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Exact rational bounds for the endpoint model coefficients

Only rational interval arithmetic is needed after the six candidate parameters
have been enclosed. This calculation keeps the two coefficients of the signed
logarithmic model separate.
-/

@[expose] public noncomputable section

open Set CAS.Continuum RationalInterval

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral.Endpoint

private def reactionBox : RationalInterval := ⟨⟨-193 / 100, -191 / 100⟩, by norm_num⟩

private def curvatureBox : RationalInterval := ⟨⟨1 / 4, 27 / 100⟩, by norm_num⟩

private def logBox : RationalInterval := ⟨⟨21118 / 100000, 21119 / 100000⟩, by norm_num⟩

private def slopeBox : RationalInterval := ⟨⟨66345 / 100000, 66346 / 100000⟩, by norm_num⟩

private def secondBox : RationalInterval := ⟨⟨-18032 / 100000, -18031 / 100000⟩, by norm_num⟩

private def thirdBox : RationalInterval := ⟨⟨-54121 / 1000, -54120 / 1000⟩, by norm_num⟩

private def distanceBox : RationalInterval := ⟨⟨0, 1 / 800⟩, by norm_num⟩

private def constantInterval : RationalInterval :=
  (((((reactionBox.mul secondBox).mul (const (1 / 2))).sub
      ((slopeBox.mul curvatureBox).mul (const (1 / 2)))).sub
      ((slopeBox.mul logBox).mul (const (1 / 4)))).add
    ((((reactionBox.mul thirdBox).neg.mul (const (1 / 3))).sub
      ((secondBox.mul logBox).mul (const (1 / 4)))).mul distanceBox)).add
    ((((thirdBox.mul curvatureBox).mul (const (1 / 12))).add
      ((thirdBox.mul logBox).mul (const (5 / 24)))).mul (distanceBox.powNat 2))

private def logarithmicInterval : RationalInterval :=
  ((slopeBox.mul logBox).mul (const (1 / 2))).sub
    (((thirdBox.mul logBox).mul (const (1 / 12))).mul (distanceBox.powNat 2))

/-- The regular and logarithmic coefficients lie in explicit rational intervals. -/
theorem endpoint_model_coefficients_mem {A K a s q t r : ℝ}
    (hA : A ∈ Icc (-193 / 100 : ℝ) (-191 / 100))
    (hK : K ∈ Icc (1 / 4 : ℝ) (27 / 100))
    (ha : a ∈ Icc (21118 / 100000 : ℝ) (21119 / 100000))
    (hs : s ∈ Icc (66345 / 100000 : ℝ) (66346 / 100000))
    (hq : q ∈ Icc (-18032 / 100000 : ℝ) (-18031 / 100000))
    (ht : t ∈ Icc (-54121 / 1000 : ℝ) (-54120 / 1000))
    (hr : r ∈ Icc (0 : ℝ) (1 / 800)) :
    (A * q / 2 - s * K / 2 - s * a / 4 +
        (-A * t / 3 - q * a / 4) * r + (t * K / 12 + 5 * t * a / 24) * r ^ 2) ∈
      Icc (3 / 1000 : ℝ) (1 / 10) ∧
    (s * a / 2 - t * a / 12 * r ^ 2) ∈ Icc (7 / 100 : ℝ) (7008 / 100000) := by
  have hA' : reactionBox.MemReal A := by
    norm_num only [MemReal, reactionBox, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_zero]
    constructor <;> linarith [hA.1, hA.2]
  have hK' : curvatureBox.MemReal K := by
    norm_num only [MemReal, curvatureBox, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_zero]
    exact hK
  have ha' : logBox.MemReal a := by
    norm_num only [MemReal, logBox, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_zero]
    constructor <;> linarith [ha.1, ha.2]
  have hs' : slopeBox.MemReal s := by
    norm_num only [MemReal, slopeBox, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_zero]
    constructor <;> linarith [hs.1, hs.2]
  have hq' : secondBox.MemReal q := by
    norm_num only [MemReal, secondBox, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_zero]
    constructor <;> linarith [hq.1, hq.2]
  have ht' : thirdBox.MemReal t := by
    norm_num only [MemReal, thirdBox, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_zero]
    constructor <;> linarith [ht.1, ht.2]
  have hr' : distanceBox.MemReal r := by
    norm_num only [MemReal, distanceBox, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_zero]
    exact hr
  have hconstant := add_sound
    (add_sound
      (sub_sound
        (sub_sound (mul_sound (mul_sound hA' hq') (memReal_const (1 / 2)))
          (mul_sound (mul_sound hs' hK') (memReal_const (1 / 2))))
        (mul_sound (mul_sound hs' ha') (memReal_const (1 / 4))))
      (mul_sound
        (sub_sound (mul_sound (neg_sound (mul_sound hA' ht')) (memReal_const (1 / 3)))
          (mul_sound (mul_sound hq' ha') (memReal_const (1 / 4)))) hr'))
    (mul_sound
      (add_sound (mul_sound (mul_sound ht' hK') (memReal_const (1 / 12)))
        (mul_sound (mul_sound ht' ha') (memReal_const (5 / 24)))) (powNat_sound hr' 2))
  have hlogarithmic := sub_sound
    (mul_sound (mul_sound hs' ha') (memReal_const (1 / 2)))
    (mul_sound (mul_sound (mul_sound ht' ha') (memReal_const (1 / 12))) (powNat_sound hr' 2))
  have hc : constantInterval.MemReal
      (A * q / 2 - s * K / 2 - s * a / 4 +
        (-A * t / 3 - q * a / 4) * r + (t * K / 12 + 5 * t * a / 24) * r ^ 2) := by
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hconstant
    convert hconstant using 1 <;> cas
  have hl : logarithmicInterval.MemReal (s * a / 2 - t * a / 12 * r ^ 2) := by
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hlogarithmic
    convert hlogarithmic using 1 <;> cas
  have hcQ : (3 / 1000 : ℚ) ≤ constantInterval.lo ∧
      constantInterval.hi ≤ 1 / 10 := by cega [fast]
  have hlQ : (7 / 100 : ℚ) ≤ logarithmicInterval.lo ∧
      logarithmicInterval.hi ≤ 7008 / 100000 := by cega [fast]
  have hcL := (Rat.cast_le (K := ℝ)).mpr hcQ.1
  have hcU := (Rat.cast_le (K := ℝ)).mpr hcQ.2
  have hlL := (Rat.cast_le (K := ℝ)).mpr hlQ.1
  have hlU := (Rat.cast_le (K := ℝ)).mpr hlQ.2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hcL hcU hlL hlU
  refine ⟨⟨hcL.trans hc.1, hc.2.trans hcU⟩, ⟨hlL.trans hl.1, ?_⟩⟩
  linarith only [hl.2, hlU]

end DeGregorio.Certificates.Residual.RightNormalizedIntegral.Endpoint
