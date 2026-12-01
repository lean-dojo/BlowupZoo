/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.EnergyWeights.Definitions
public import DeGregorio.Certificates.WeightFloor
import CAS.ExactTactic

/-!
# Rational comparisons for the origin weight

Positive Bernstein expansions compare the singular numerator with seven affine
bounds for the canonical denominator. All intervals are closed. In the first
four regions, the affine bound vanishes at zero and one power of `x` cancels.
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor

open Profiles _root_.DeGregorio.LinearStability

local notation "N" => singularKernel 10 (1 / 200) (1 / 250)

/-- Cleared comparison when the denominator bound is proportional to `x`. -/
def originPolynomial (m x : ℝ) : ℝ :=
  3 * x ^ 4 - 500 * x ^ 2 + 100000 + (23 / 1000) * m * (5000 + 50 * x ^ 2 - x ^ 4)

/-- Cleared comparison for the affine denominator bound `(m * x + b) / 1000`. -/
def affinePolynomial (m b x : ℝ) : ℝ :=
  3 * x ^ 5 - 500 * x ^ 3 + 100000 * x +
    (23 / 1000) * (5000 + 50 * x ^ 2 - x ^ 4) * (m * x + b)

/-- Positive Bernstein coefficients certify the comparison on `[0, 2]`. -/
theorem origin_800_nonneg {x : ℝ} (hx : x ∈ Icc 0 2) :
    0 ≤ originPolynomial (-800) x := by
  let z : ℝ := (x - 0) / 2
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : originPolynomial (-800) x =
      8000 * z ^ 0 * (1 - z) ^ 4 +
      32000 * z ^ 1 * (1 - z) ^ 3 +
      42320 * z ^ 2 * (1 - z) ^ 2 +
      20640 * z ^ 3 * (1 - z) ^ 1 +
      (13312 / 5) * z ^ 4 * (1 - z) ^ 0 := by
    dsimp [z, originPolynomial]
    cas
  rw [he]
  positivity

/-- Positive Bernstein coefficients certify the comparison on `[2, 3]`. -/
theorem origin_772_nonneg {x : ℝ} (hx : x ∈ Icc 2 3) :
    0 ≤ originPolynomial (-772) x := by
  let z : ℝ := (x - 2) / 1
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : originPolynomial (-772) x =
      (750112 / 125) * z ^ 0 * (1 - z) ^ 4 +
      (2389572 / 125) * z ^ 1 * (1 - z) ^ 3 +
      (2556837 / 125) * z ^ 2 * (1 - z) ^ 2 +
      (966162 / 125) * z ^ 3 * (1 - z) ^ 1 +
      (102759 / 250) * z ^ 4 * (1 - z) ^ 0 := by
    dsimp [z, originPolynomial]
    cas
  rw [he]
  positivity

/-- Positive Bernstein coefficients certify the comparison on `[3, 7/2]`. -/
theorem origin_734_nonneg {x : ℝ} (hx : x ∈ Icc 3 (7 / 2)) :
    0 ≤ originPolynomial (-734) x := by
  let z : ℝ := (x - 3) / (1 / 2)
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : originPolynomial (-734) x =
      (2551771 / 500) * z ^ 0 * (1 - z) ^ 4 +
      (2181937 / 125) * z ^ 1 * (1 - z) ^ 3 +
      (10838809 / 500) * z ^ 2 * (1 - z) ^ 2 +
      (11432739 / 1000) * z ^ 3 * (1 - z) ^ 1 +
      (16866541 / 8000) * z ^ 4 * (1 - z) ^ 0 := by
    dsimp [z, originPolynomial]
    cas
  rw [he]
  positivity

/-- Positive Bernstein coefficients certify the comparison on `[7/2, 4]`. -/
theorem origin_710_nonneg {x : ℝ} (hx : x ∈ Icc (7 / 2) 4) :
    0 ≤ originPolynomial (-710) x := by
  let z : ℝ := (x - (7 / 2)) / (1 / 2)
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : originPolynomial (-710) x =
      (8197733 / 1600) * z ^ 0 * (1 - z) ^ 4 +
      (1754413 / 100) * z ^ 1 * (1 - z) ^ 3 +
      (4383391 / 200) * z ^ 2 * (1 - z) ^ 2 +
      (293242 / 25) * z ^ 3 * (1 - z) ^ 1 +
      (55862 / 25) * z ^ 4 * (1 - z) ^ 0 := by
    dsimp [z, originPolynomial]
    cas
  rw [he]
  positivity

/-- Positive Bernstein coefficients certify the comparison on `[4, 9/2]`. -/
theorem transition_nonneg {x : ℝ} (hx : x ∈ Icc 4 (9 / 2)) :
    0 ≤ affinePolynomial (-175) (-(4415 / 2)) x := by
  let z : ℝ := (x - 4) / (1 / 2)
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : affinePolynomial (-175) (-(4415 / 2)) x =
      (16543 / 50) * z ^ 0 * (1 - z) ^ 5 +
      (1280109 / 50) * z ^ 1 * (1 - z) ^ 4 +
      (78963403 / 800) * z ^ 2 * (1 - z) ^ 3 +
      (14596267 / 100) * z ^ 3 * (1 - z) ^ 2 +
      (618105301 / 6400) * z ^ 4 * (1 - z) ^ 1 +
      (76958197 / 3200) * z ^ 5 * (1 - z) ^ 0 := by
    dsimp [z, affinePolynomial]
    cas
  rw [he]
  positivity

/-- Positive Bernstein coefficients certify the comparison on `[9/2, 6]`. -/
theorem middle_nonneg {x : ℝ} (hx : x ∈ Icc (9 / 2) 6) :
    0 ≤ affinePolynomial (-200) (-2250) x := by
  let z : ℝ := (x - (9 / 2)) / (3 / 2)
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : affinePolynomial (-200) (-2250) x =
      (1304559 / 320) * z ^ 0 * (1 - z) ^ 5 +
      (5510343 / 64) * z ^ 1 * (1 - z) ^ 4 +
      (2442903 / 8) * z ^ 2 * (1 - z) ^ 3 +
      (3569085 / 8) * z ^ 3 * (1 - z) ^ 2 +
      301323 * z ^ 4 * (1 - z) ^ 1 +
      (392928 / 5) * z ^ 5 * (1 - z) ^ 0 := by
    dsimp [z, affinePolynomial]
    cas
  rw [he]
  positivity

/-- Positive Bernstein coefficients certify the comparison on `[6, 10]`. -/
theorem right_nonneg {x : ℝ} (hx : x ∈ Icc 6 10) :
    0 ≤ affinePolynomial 0 (-4000) x := by
  let z : ℝ := (x - 6) / 4
  have hz0 : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : affinePolynomial 0 (-4000) x =
      8960 * z ^ 0 * (1 - z) ^ 5 +
      403712 * z ^ 1 * (1 - z) ^ 4 +
      1729280 * z ^ 2 * (1 - z) ^ 3 +
      3033600 * z ^ 3 * (1 - z) ^ 2 +
      2496000 * z ^ 4 * (1 - z) ^ 1 +
      800000 * z ^ 5 * (1 - z) ^ 0 := by
    dsimp [z, affinePolynomial]
    cas
  rw [he]
  positivity

/-- A nonnegative origin polynomial gives the singular numerator comparison. -/
theorem numerator_origin {m x : ℝ} (hx : x ∈ Ioo 0 10)
    (hp : 0 ≤ originPolynomial m x) :
    comparisonPhi x * (-(m * x / 1000)) ≤ -N x := by
  have hx0 := hx.1
  have hxL : 0 < 100 - x ^ 2 := by nlinarith [hx.2]
  have hden : 0 < 1000 * x ^ 3 * (100 - x ^ 2) := by positivity
  have he : (-N x - comparisonPhi x * (-(m * x / 1000))) *
      (1000 * x ^ 3 * (100 - x ^ 2)) = originPolynomial m x := by
    unfold singularKernel comparisonPhi originPolynomial
    simp only [zpow_neg]
    cas using And.intro hx0.ne' hxL.ne'
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_right hden).mp
  rw [he]
  exact hp

/-- A nonnegative affine polynomial gives the singular numerator comparison. -/
theorem numerator_affine {m b x : ℝ} (hx : x ∈ Ioo 0 10)
    (hp : 0 ≤ affinePolynomial m b x) :
    comparisonPhi x * (-((m * x + b) / 1000)) ≤ -N x := by
  have hx0 := hx.1
  have hxL : 0 < 100 - x ^ 2 := by nlinarith [hx.2]
  have hden : 0 < 1000 * x ^ 4 * (100 - x ^ 2) := by positivity
  have he : (-N x - comparisonPhi x * (-((m * x + b) / 1000))) *
      (1000 * x ^ 4 * (100 - x ^ 2)) = affinePolynomial m b x := by
    unfold singularKernel comparisonPhi affinePolynomial
    simp only [zpow_neg]
    cas using And.intro hx0.ne' hxL.ne'
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_right hden).mp
  rw [he]
  exact hp

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor
