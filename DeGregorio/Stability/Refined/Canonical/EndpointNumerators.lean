/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Stability.Refined.Canonical.EndpointBounds
public import DeGregorio.LinearStability.VelocityMoments.Normalization

/-!
# Endpoint bounds for the refined Gram numerators

The endpoint logarithm is retained on regular panels. On the last two panels,
splitting it at the fixed distance `1/400` gives a small explicit bound for its
product with the endpoint distance. The canonical coefficient factorizations
then control the remaining numerators without a sampled endpoint value.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Set
open _root_.DeGregorio.LinearStability

private theorem log_eight_thousand_le : Real.log 8000 ≤ 10 := by
  have h (y : ℝ) (hy : y ∈ Icc (8000 : ℝ) 8000) : Real.log y ≤ 10 := by
    cega
  exact h 8000 ⟨le_rfl, le_rfl⟩

/-- The logarithmic normalization residue is small throughout the last two panels. -/
private theorem abs_gc_mul_sub_le_right {x : ℝ} (hx : x ∈ Ico (3999 / 400 : ℝ) 10) :
    |VelocityMoments.gc 10 x * (10 - x)| ≤ 1 / 1000 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hr : 0 < 10 - x := by linarith [hx.2]
  have hrle : 10 - x ≤ 1 / 400 := by linarith [hx.1]
  have hp : 0 < 10 + x := by linarith
  have hlog : 0 ≤ Real.log ((10 + x) / (10 - x)) :=
    Real.log_nonneg ((le_div_iff₀ hr).mpr (by linarith))
  have hratio : (10 + x) / (10 - x) ≤ 20 / (10 - x) :=
    div_le_div_of_nonneg_right (by linarith [hx.2]) hr.le
  have hsplit : Real.log (20 / (10 - x)) =
      Real.log 8000 + Real.log (1 / (400 * (10 - x))) := by
    rw [← Real.log_mul (by norm_num : (8000 : ℝ) ≠ 0)
      (by positivity : 1 / (400 * (10 - x)) ≠ 0)]
    congr 1
    cas using hr
  have hupper : Real.log ((10 + x) / (10 - x)) ≤
      Real.log 8000 + Real.log (1 / (400 * (10 - x))) := by
    rw [← hsplit]
    exact Real.log_le_log (div_pos hp hr) hratio
  have hc : 0 < 1 / (400 * (10 - x)) := by positivity
  have hcsmall : (10 - x) * Real.log (1 / (400 * (10 - x))) ≤
      1 / 400 - (10 - x) := by
    calc
      _ ≤ (10 - x) * (1 / (400 * (10 - x)) - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hc) hr.le
      _ = _ := by cas using hr
  have hbound : (10 - x) * Real.log ((10 + x) / (10 - x)) ≤ 11 / 400 := by
    have h₀ := mul_le_mul_of_nonneg_left hupper hr.le
    have h₁ := mul_le_mul_of_nonneg_left log_eight_thousand_le hr.le
    nlinarith
  have heq : |VelocityMoments.gc 10 x * (10 - x)| =
      ((10 - x) * Real.log ((10 + x) / (10 - x))) / (10 * Real.pi) := by
    unfold VelocityMoments.gc
    rw [abs_of_nonneg (mul_nonneg (div_nonneg hlog (by positivity)) hr.le)]
    cas
  rw [heq]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 10 * Real.pi)).mpr
  nlinarith [Real.pi_gt_three]

private theorem origin_scaled_kernel_bound {x v : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 800))
    (hv : |v * (10 - x)| ≤ 2 / Real.pi) : |x * v| ≤ 1 / 100 := by
  have hr : 0 < 10 - x := by linarith [hx.2]
  have hp : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  rw [abs_mul, abs_of_pos hr] at hv
  have hvle : |v| ≤ 1 := by
    have h := hv.trans hp
    nlinarith [abs_nonneg v, hx.2]
  rw [abs_mul, abs_of_pos hx.1]
  nlinarith [abs_nonneg v, hx.2]

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "AX" => refinedCoefficientRightDeriv
local notation "n₀" => Refined.numerators 10 A₀ AX

/-- All six numerators have uniformly bounded origin residues. -/
theorem abs_coord_mul_numerators_le_origin {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 800)) (i : Fin 3 × Bool) :
    |x * n₀ i x| ≤ 2 := by
  have hx10 : x ∈ Ioo (0 : ℝ) 10 := ⟨hx.1, by linarith [hx.2]⟩
  have hx0 := hx.1.ne'
  have hs : x ≤ 13 / 2 := by linarith [hx.2]
  have ha := (abs_scaledCoefficients_origin hx).1
  have hb := (abs_scaledCoefficients_origin hx).2
  have hgc : |x * VelocityMoments.gc 10 x| ≤ 1 / 100 :=
    origin_scaled_kernel_bound hx (VelocityMoments.abs_gc_mul_sub_le (by norm_num) hx10)
  have hgL : |x * VelocityMoments.gL 10 x| ≤ 1 / 100 :=
    origin_scaled_kernel_bound hx (VelocityMoments.abs_gL_mul_sub_le (by norm_num) hx10)
  have hg0 : |x * VelocityMoments.g0 x| ≤ 1 := by
    have heq : x * VelocityMoments.g0 x = -(2 / Real.pi) := by
      unfold VelocityMoments.g0
      cas using hx0
    rw [heq, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    exact (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hcor : 0 ≤ 49 * Real.pi / 4400 := by positivity
  obtain ⟨i, b⟩ := i
  fin_cases i <;> cases b
  · exact hgc.trans (by norm_num)
  · change |x * Refined.r1 10 A₀ x| ≤ 2
    have heq : x * Refined.r1 10 A₀ x =
        x * A₀ x - 7 / 100 + (49 * Real.pi / 4400) * (x * VelocityMoments.gc 10 x) := by
      unfold Refined.r1
      cas using hx0
    rw [heq]
    calc
      _ ≤ |x * A₀ x| + |(7 / 100 : ℝ)| +
          |(49 * Real.pi / 4400) * (x * VelocityMoments.gc 10 x)| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ 2 := by
        rw [abs_mul (49 * Real.pi / 4400), abs_of_nonneg hcor]
        norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 100)]
        have h := mul_le_mul_of_nonneg_left hgc hcor
        nlinarith [Real.pi_lt_four]
  · change |x * (VelocityMoments.gc 10 x + VelocityMoments.g0 x)| ≤ 2
    rw [mul_add]
    exact (abs_add_le _ _).trans (by linarith)
  · change |x * Refined.r2 AX x| ≤ 2
    simp only [Refined.r2, Refined.stepLeft, ite_eq_left hs, mul_one]
    have heq : x * (x * AX x) = x ^ 2 * AX x := by cas
    rw [heq]
    exact hb.trans (by norm_num)
  · change |x * (VelocityMoments.gc 10 x + VelocityMoments.gL 10 x)| ≤ 2
    rw [mul_add]
    exact (abs_add_le _ _).trans (by linarith)
  · change |x * Refined.r3 10 AX x| ≤ 2
    simp only [Refined.r3, Refined.stepRight, Refined.stepLeft, ite_eq_left hs,
      sub_self, mul_zero, abs_zero]
    norm_num

/-- Bounds for the six residues on the last two spline panels. -/
def rightNumeratorResidueBound (i : Fin 3 × Bool) : ℚ :=
  match i with
  | (0, false) => 1 / 1000
  | (0, true) => 1 / 1000
  | (1, false) => 1 / 200
  | (1, true) => 0
  | (2, false) => 1 / 2
  | (2, true) => 1 / 3200

/-- Every numerator has a quantified residue bound at the right endpoint. -/
theorem abs_sub_mul_numerators_le_right {x : ℝ}
    (hx : x ∈ Ico (3999 / 400 : ℝ) 10) (i : Fin 3 × Bool) :
    |(10 - x) * n₀ i x| ≤ (rightNumeratorResidueBound i : ℝ) := by
  have hx9 : 9 ≤ x := by linarith [hx.1]
  have hx0 : 0 < x := by linarith
  have hr : 0 < 10 - x := by linarith [hx.2]
  have hp : 0 < 10 + x := by linarith
  have hrle : 10 - x ≤ 1 / 400 := by linarith [hx.1]
  have hs : ¬x ≤ 13 / 2 := by linarith
  have ha := (abs_scaledCoefficients_right hx).1
  have hb := (abs_scaledCoefficients_right hx).2
  have haA : |A₀ x| ≤ 1 / 9 := by
    rw [abs_mul, abs_of_pos hx0] at ha
    nlinarith [mul_le_mul_of_nonneg_right hx9 (abs_nonneg (A₀ x))]
  have hra : |(10 - x) * A₀ x| ≤ 1 / 3600 := by
    rw [abs_mul, abs_of_pos hr]
    nlinarith [mul_le_mul_of_nonneg_left haA hr.le]
  have hratio : (10 - x) / x ≤ 1 / 3600 := by
    apply (div_le_iff₀ hx0).mpr
    linarith
  have hratio0 : 0 ≤ (10 - x) / x := div_nonneg hr.le hx0.le
  have hgc : |(10 - x) * VelocityMoments.gc 10 x| ≤ 1 / 1000 := by
    simpa only [mul_comm] using abs_gc_mul_sub_le_right hx
  have hg0 : |(10 - x) * VelocityMoments.g0 x| ≤ 1 / 1000 := by
    have heq : (10 - x) * VelocityMoments.g0 x =
        -(2 / Real.pi) * ((10 - x) / x) := by
      unfold VelocityMoments.g0
      cas using hx0
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi),
      abs_of_nonneg hratio0]
    have hpi : 2 / Real.pi ≤ 1 :=
      (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have h := mul_le_mul_of_nonneg_right hpi hratio0
    linarith
  have hgL : |(10 - x) * VelocityMoments.gL 10 x| ≤ 1 / 3 := by
    have hV : 100 - x ^ 2 ≠ 0 := by nlinarith [hx.2]
    have heq : (10 - x) * VelocityMoments.gL 10 x =
        2 * x / (Real.pi * (10 + x)) := by
      unfold VelocityMoments.gL
      cas using hV hr hp
    rw [heq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * x / (Real.pi * (10 + x)))]
    apply (div_le_iff₀ (mul_pos Real.pi_pos hp)).mpr
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp.le]
  have hcor : 0 ≤ 49 * Real.pi / 4400 := by positivity
  obtain ⟨i, b⟩ := i
  fin_cases i <;> cases b <;>
    norm_num only [rightNumeratorResidueBound, Rat.cast_div, Rat.cast_one, Rat.cast_zero,
      Rat.cast_ofNat]
  · exact hgc
  · change |(10 - x) * Refined.r1 10 A₀ x| ≤ 1 / 1000
    have heq : (10 - x) * Refined.r1 10 A₀ x =
        (10 - x) * A₀ x - (7 / 100) * ((10 - x) / x) +
          (49 * Real.pi / 4400) * ((10 - x) * VelocityMoments.gc 10 x) := by
      unfold Refined.r1
      cas using hx0
    rw [heq]
    calc
      _ ≤ |(10 - x) * A₀ x| + |(7 / 100) * ((10 - x) / x)| +
          |(49 * Real.pi / 4400) * ((10 - x) * VelocityMoments.gc 10 x)| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ 1 / 1000 := by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) hratio0),
          abs_mul (49 * Real.pi / 4400), abs_of_nonneg hcor]
        have h := mul_le_mul_of_nonneg_left hgc hcor
        nlinarith [Real.pi_lt_four]
  · change |(10 - x) * (VelocityMoments.gc 10 x + VelocityMoments.g0 x)| ≤ 1 / 200
    rw [mul_add]
    exact (abs_add_le _ _).trans (by linarith)
  · change |(10 - x) * Refined.r2 AX x| ≤ 0
    simp only [Refined.r2, Refined.stepLeft, ite_eq_right hs, mul_zero, abs_zero, le_refl]
  · change |(10 - x) * (VelocityMoments.gc 10 x + VelocityMoments.gL 10 x)| ≤ 1 / 2
    rw [mul_add]
    exact (abs_add_le _ _).trans (by linarith)
  · change |(10 - x) * Refined.r3 10 AX x| ≤ 1 / 3200
    have heq : (10 - x) * (x ^ 2 * AX x) = x ^ 2 * ((10 - x) * AX x) := by cas
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg x)] at hb
    have hx2 : 81 ≤ x ^ 2 := by nlinarith
    have hb' : |(10 - x) * AX x| ≤ 10 / 81 := by
      nlinarith [mul_le_mul_of_nonneg_right hx2 (abs_nonneg ((10 - x) * AX x))]
    have heq' : (10 - x) * Refined.r3 10 AX x =
        -(10 - x) * ((10 - x) * AX x) := by
      simp only [Refined.r3, Refined.stepRight, Refined.stepLeft, ite_eq_right hs,
        sub_zero, mul_one]
      cas
    rw [heq', abs_mul, abs_neg, abs_of_pos hr]
    nlinarith [mul_le_mul_of_nonneg_left hb' hr.le]

end DeGregorio.Stability.Refined.Canonical
