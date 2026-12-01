/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Weights
public import DeGregorio.Certificates.WeightFloor

/-!
# Rational numerator comparisons for the reflected weight

Positive Bernstein expansions certify the entire left interval and each of the
five right intervals. These inequalities are independent of the spline data.
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor

open _root_.DeGregorio.LinearStability

local notation "N" => singularKernel 10 (1 / 200) (1 / 250)

/-- Cleared comparison with the global denominator bound four. -/
def leftPolynomial (x : ℝ) : ℝ :=
  -3 * x ^ 6 - 68 * x ^ 5 + 800 * x ^ 4 - 6800 * x ^ 3 - 150000 * x ^ 2 + 10000000

/-- Cleared comparison with an affine denominator magnitude `c * (10 - x)`. -/
def rightPolynomial (c x : ℝ) : ℝ :=
  -17 * c * x ^ 5 - 1700 * c * x ^ 3 + 3 * x ^ 5 + 30 * x ^ 4 -
    500 * x ^ 3 - 5000 * x ^ 2 + 100000 * x + 1000000

/-- The comparison polynomial is nonnegative on `[0, 6]`. -/
private theorem leftPolynomial_nonneg {x : ℝ} (hx : x ∈ Icc 0 6) :
    0 ≤ leftPolynomial x := by
  let z : ℝ := (x - 0) / 6
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : leftPolynomial x =
      10000000 * z ^ 0 * (1 - z) ^ 6 +
      60000000 * z ^ 1 * (1 - z) ^ 5 +
      144600000 * z ^ 2 * (1 - z) ^ 4 +
      176931200 * z ^ 3 * (1 - z) ^ 3 +
      114230400 * z ^ 4 * (1 - z) ^ 2 +
      35538432 * z ^ 5 * (1 - z) ^ 1 +
      3499264 * z ^ 6 * (1 - z) ^ 0 := by
    dsimp [z, leftPolynomial]
    ring
  rw [he]
  positivity

/-- The comparison polynomial is nonnegative on `[6, 7]`. -/
theorem rightPolynomial_57_nonneg {x : ℝ} (hx : x ∈ Icc 6 7) :
    0 ≤ rightPolynomial (57 / 100) x := by
  let z : ℝ := (x - 6) / 1
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : rightPolynomial (57 / 100) x =
      (27238864 / 25) * z ^ 0 * (1 - z) ^ 5 +
      (26558448 / 5) * z ^ 1 * (1 - z) ^ 4 +
      (51559002 / 5) * z ^ 2 * (1 - z) ^ 3 +
      (49788259 / 5) * z ^ 3 * (1 - z) ^ 2 +
      (47787173 / 10) * z ^ 4 * (1 - z) ^ 1 +
      (91072417 / 100) * z ^ 5 * (1 - z) ^ 0 := by
    dsimp [z, rightPolynomial]
    ring
  rw [he]
  positivity

/-- The comparison polynomial is nonnegative on `[7, 8]`. -/
theorem rightPolynomial_55_nonneg {x : ℝ} (hx : x ∈ Icc 7 8) :
    0 ≤ rightPolynomial (55 / 100) x := by
  let z : ℝ := (x - 7) / 1
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : rightPolynomial (55 / 100) x =
      (18562011 / 20) * z ^ 0 * (1 - z) ^ 5 +
      4424486 * z ^ 1 * (1 - z) ^ 4 +
      8368843 * z ^ 2 * (1 - z) ^ 3 +
      7836912 * z ^ 3 * (1 - z) ^ 2 +
      3624544 * z ^ 4 * (1 - z) ^ 1 +
      (3300416 / 5) * z ^ 5 * (1 - z) ^ 0 := by
    dsimp [z, rightPolynomial]
    ring
  rw [he]
  positivity

/-- The comparison polynomial is nonnegative on `[8, 9]`. -/
theorem rightPolynomial_53_nonneg {x : ℝ} (hx : x ∈ Icc 8 9) :
    0 ≤ rightPolynomial (53 / 100) x := by
  let z : ℝ := (x - 8) / 1
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : rightPolynomial (53 / 100) x =
      (17215808 / 25) * z ^ 0 * (1 - z) ^ 5 +
      (15662624 / 5) * z ^ 1 * (1 - z) ^ 4 +
      (27929504 / 5) * z ^ 2 * (1 - z) ^ 3 +
      (24222947 / 5) * z ^ 3 * (1 - z) ^ 2 +
      (10091018 / 5) * z ^ 4 * (1 - z) ^ 1 +
      (31561651 / 100) * z ^ 5 * (1 - z) ^ 0 := by
    dsimp [z, rightPolynomial]
    ring
  rw [he]
  positivity

/-- The comparison polynomial is nonnegative on `[9, 19/2]`. -/
theorem rightPolynomial_49_nonneg {x : ℝ} (hx : x ∈ Icc 9 (19 / 2)) :
    0 ≤ rightPolynomial (49 / 100) x := by
  let z : ℝ := (x - 9) / (1 / 2)
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : rightPolynomial (49 / 100) x =
      (40534183 / 100) * z ^ 0 * (1 - z) ^ 5 +
      (73042573 / 40) * z ^ 1 * (1 - z) ^ 4 +
      (129380893 / 40) * z ^ 2 * (1 - z) ^ 3 +
      (224002243 / 80) * z ^ 3 * (1 - z) ^ 2 +
      (375687723 / 320) * z ^ 4 * (1 - z) ^ 1 +
      (600946433 / 3200) * z ^ 5 * (1 - z) ^ 0 := by
    dsimp [z, rightPolynomial]
    ring
  rw [he]
  positivity

/-- The comparison polynomial is nonnegative on `[19/2, 10]`. -/
theorem rightPolynomial_47_nonneg {x : ℝ} (hx : x ∈ Icc (19 / 2) 10) :
    0 ≤ rightPolynomial (47 / 100) x := by
  let z : ℝ := (x - (19 / 2)) / (1 / 2)
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : rightPolynomial (47 / 100) x =
      (778416199 / 3200) * z ^ 0 * (1 - z) ^ 5 +
      (31768193 / 32) * z ^ 1 * (1 - z) ^ 4 +
      (12170669 / 8) * z ^ 2 * (1 - z) ^ 3 +
      (2078865 / 2) * z ^ 3 * (1 - z) ^ 2 +
      269600 * z ^ 4 * (1 - z) ^ 1 +
      2000 * z ^ 5 * (1 - z) ^ 0 := by
    dsimp [z, rightPolynomial]
    ring
  rw [he]
  positivity

/-- The global denominator bound suffices for the reflected weight to the left of six. -/
theorem numerator_left {x : ℝ} (hx : x ∈ Ioc 0 6) :
    4 * endpointPhi x ≤ -N x := by
  have hx0 := hx.1
  have hp : 0 < 100 - x ^ 2 := by nlinarith [hx.2]
  have hden : 0 < 1000 * x ^ 3 * (100 - x ^ 2) ^ 2 := by positivity
  have he : (-N x - 4 * endpointPhi x) * (1000 * x ^ 3 * (100 - x ^ 2) ^ 2) =
      leftPolynomial x := by
    unfold singularKernel endpointPhi leftPolynomial
    simp only [zpow_neg]
    have hm : x - 10 ≠ 0 := by linarith [hx.2]
    have hp' : x + 10 ≠ 0 := by linarith
    have hp10 : (10 : ℝ) ^ 2 - x ^ 2 ≠ 0 := by convert hp.ne' using 1; norm_num
    field_simp [hx0.ne', hp.ne', hp10, hm, hp']
    ring
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_right hden).mp
  rw [he]
  exact leftPolynomial_nonneg ⟨hx.1.le, hx.2⟩

/-- A nonnegative right polynomial proves the rational numerator comparison. -/
theorem numerator_right {x c : ℝ} (hx : x ∈ Ioo 0 10)
    (hp : 0 ≤ rightPolynomial c x) : c * (10 - x) * endpointPhi x ≤ -N x := by
  have hx0 := hx.1
  have hxL : 0 < 10 - x := sub_pos.mpr hx.2
  have hxplus : 0 < x + 10 := by linarith
  have hden : 0 < 1000 * x ^ 3 * (10 - x) * (x + 10) ^ 2 := by positivity
  have he : (-N x - c * (10 - x) * endpointPhi x) *
      (1000 * x ^ 3 * (10 - x) * (x + 10) ^ 2) = rightPolynomial c x := by
    unfold singularKernel endpointPhi rightPolynomial
    simp only [zpow_neg]
    have hm : x - 10 ≠ 0 := (sub_neg.mpr hx.2).ne
    have hp' : (10 : ℝ) ^ 2 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp [hx0.ne', hxL.ne', hxplus.ne', hm, hp']
    ring
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_right hden).mp
  rw [he]
  exact hp

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor
