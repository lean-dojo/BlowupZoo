/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.Basic
import Euler.Analysis.Gevrey.Functions
import Euler.Analysis.Gevrey.Inverse
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CAS.ExactTactic
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The periodic profile `f_δ`

The profile `f_δ(t) = arctan(sin t / (1 + δ - cos t))` is smooth, odd, `2π`-periodic and has mean
zero. Its derivative `((1 + δ) cos t - 1) / ((1 + δ)² - 2(1 + δ) cos t + 1)` equals `δ⁻¹` at zero
and lies between `-1` and `δ⁻¹`, and all derivatives satisfy `|f_δ⁽ⁿ⁾| ≤ 100 δ⁻² (40 δ⁻²)ⁿ (n!)²`.
These are the properties (3.4) required of the profile in §3.1. The paper builds `f_δ` as the
primitive of a rescaled bump, and this closed form satisfies the same estimates.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

section

namespace Euler.PeriodicProfile

open scoped ContDiff
open Real
open Euler.Gevrey Euler.GevreyInverse Euler.GevreyFunctions

/-- Explicit smooth periodic profile with a narrow positive derivative peak. -/
@[expose] def profile (δ t : ℝ) : ℝ := arctan (sin t / (1 + δ - cos t))

/-- Denominator of the derivative of the periodic profile. -/
def denominator (δ t : ℝ) : ℝ := (1 + δ) ^ 2 - 2 * (1 + δ) * cos t + 1

/-- `1 + δ - cos t > 0` for `δ > 0`. -/
private theorem first_denominator_pos (δ : ℝ) (hδ : 0 < δ) (t : ℝ) : 0 < 1 + δ - cos t := by cas

/-- The derivative denominator is at least `δ²`. -/
private theorem denominator_lower (δ : ℝ) (hδ : 0 ≤ δ) (t : ℝ) : δ ^ 2 ≤ denominator δ t := by cas

/-- The derivative denominator is positive for `δ > 0`. -/
private theorem denominator_pos (δ : ℝ) (hδ : 0 < δ) (t : ℝ) : 0 < denominator δ t :=
  lt_of_lt_of_le (sq_pos_of_pos hδ) (denominator_lower δ hδ.le t)

/-- The profile is smooth. -/
theorem profile_contDiff (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ ∞ (profile δ) := by
  apply contDiff_arctan.comp
  exact contDiff_sin.div ((contDiff_const.add contDiff_const).sub contDiff_cos)
    (fun t ↦ (first_denominator_pos δ hδ t).ne')

/-- The profile is odd. -/
theorem profile_odd (δ t : ℝ) : profile δ (-t) = -profile δ t := by cas

/-- The profile is `2π`-periodic. -/
theorem profile_periodic (δ : ℝ) : Function.Periodic (profile δ) (2 * π) := by
  intro t
  simp [profile, sin_add_two_pi, cos_add_two_pi]

/-- The derivative of the profile in closed form. -/
theorem profile_hasDerivAt (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (profile δ) (((1 + δ) * cos t - 1) / denominator δ t) t := by
  have hd := first_denominator_pos δ hδ t
  have he := denominator_pos δ hδ t
  have hs := sin_sq_add_cos_sq t
  have hg : HasDerivAt (fun x ↦ sin x / (1 + δ - cos x))
      ((cos t * (1 + δ - cos t) - sin t * sin t) / (1 + δ - cos t) ^ 2) t := by
    cas using hd
  have heq : (1 + (sin t / (1 + δ - cos t)) ^ 2)⁻¹ *
      ((cos t * (1 + δ - cos t) - sin t * sin t) / (1 + δ - cos t) ^ 2) =
      ((1 + δ) * cos t - 1) / denominator δ t := by
    have hds : (1 + δ - cos t) ^ 2 + sin t ^ 2 = denominator δ t := by
      dsimp [denominator]
      nlinarith
    have hnum : cos t * (1 + δ - cos t) - sin t * sin t = (1 + δ) * cos t - 1 := by
      nlinarith
    rw [hnum]
    field_simp [hd.ne', he.ne']
    rw [hds]
    ring
  exact hg.arctan.congr_deriv (by simpa only [one_div] using heq)

/-- The derivative of the profile in closed form. -/
private theorem profile_deriv (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    deriv (profile δ) t = ((1 + δ) * cos t - 1) / denominator δ t :=
  (profile_hasDerivAt δ hδ t).deriv

/-- `f_δ'(0) = δ⁻¹`. -/
theorem profile_deriv_zero (δ : ℝ) (hδ : 0 < δ) : deriv (profile δ) 0 = δ⁻¹ := by cas

/-- `f_δ' ≥ -1`. -/
theorem profile_deriv_lower (δ : ℝ) (hδ : 0 < δ) (t : ℝ) : -1 ≤ deriv (profile δ) t := by
  rw [profile_deriv δ hδ, le_div_iff₀ (denominator_pos δ hδ t)]
  have h := mul_pos (show 0 < 1 + δ by linarith) (first_denominator_pos δ hδ t)
  dsimp [denominator]
  nlinarith

/-- `f_δ' ≤ δ⁻¹`. -/
theorem profile_deriv_upper (δ : ℝ) (hδ : 0 < δ) (t : ℝ) : deriv (profile δ) t ≤ δ⁻¹ := by
  rw [profile_deriv δ hδ, inv_eq_one_div,
    div_le_div_iff₀ (denominator_pos δ hδ t) hδ]
  have h := mul_nonneg (mul_nonneg (show 0 ≤ 2 + δ by linarith)
    (show 0 ≤ 1 + δ by linarith)) (sub_nonneg.mpr (cos_le_one t))
  dsimp [denominator]
  nlinarith

/-- The profile has mean zero over a period. -/
theorem profile_mean_zero (δ : ℝ) : ∫ t in (-π)..π, profile δ t = 0 := by
  have he : (fun t ↦ profile δ (-t)) = fun t ↦ -profile δ t := funext (profile_odd δ)
  have hi := intervalIntegral.integral_comp_neg (f := profile δ) (a := -π) (b := π)
  rw [he, intervalIntegral.integral_neg] at hi
  simp only [neg_neg] at hi
  linarith

/-- The derivative denominator is smooth. -/
private theorem denominator_contDiff (δ : ℝ) : ContDiff ℝ ∞ (denominator δ) := by cas

/-- Derivatives of positive order of the denominator are bounded by `4ⁿ⁺¹ ((n+1)!)²`. -/
private theorem denominator_derivative_bound (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (n : ℕ) (t : ℝ) : |iteratedDeriv (n + 1) (denominator δ) t| ≤ majorant 4 0 (n + 1) := by
  have he : denominator δ = fun t ↦ ((1 + δ) ^ 2 + 1) - (2 * (1 + δ)) * cos t := by
    funext t
    dsimp [denominator]
    ring
  rw [he, iteratedDeriv_const_sub (by omega), iteratedDeriv_neg,
    iteratedDeriv_const_mul_field, abs_neg, abs_mul,
    abs_of_nonneg (show 0 ≤ 2 * (1 + δ) by positivity)]
  have hc := mul_le_mul_of_nonneg_left (abs_iteratedDeriv_cos_le_one (n + 1) t)
    (show 0 ≤ 2 * (1 + δ) by positivity)
  have hp : (4 : ℝ) ≤ 4 ^ (n + 1) := by
    have h : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith
  have hf : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) ^ 2 := by
    have hh : (1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_pos (n + 1)
    nlinarith
  dsimp [majorant]
  nlinarith

/-- Gevrey bound for the reciprocal of the denominator. -/
private theorem denominator_inverse_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (n : ℕ) (t : ℝ) :
    |iteratedDeriv n (fun t ↦ (denominator δ t)⁻¹) t| ≤
      (10 * (δ ^ 2)⁻¹) * majorant (40 * (δ ^ 2)⁻¹) 0 n := by
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hA : 1 ≤ (δ ^ 2)⁻¹ := by
    apply (one_le_inv₀ hδsq).2
    nlinarith
  have hb (t : ℝ) : |(denominator δ t)⁻¹| ≤ (δ ^ 2)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (denominator_pos δ hδ t))]
    exact inv_anti₀ hδsq (denominator_lower δ hδ.le t)
  have h := reciprocal_gevrey (denominator δ) (denominator_contDiff δ)
    (fun t ↦ (denominator_pos δ hδ t).ne') ((δ ^ 2)⁻¹) 4 (10 * (δ ^ 2)⁻¹)
    hA (by norm_num) (by ring_nf; rfl) hb (denominator_derivative_bound δ hδ.le hδ1) n t
  simpa only [show (4 : ℝ) * (10 * (δ ^ 2)⁻¹) = 40 * (δ ^ 2)⁻¹ by ring] using h

/-- The numerator of the derivative of the explicit periodic profile. -/
def numerator (δ t : ℝ) : ℝ := (1 + δ) * cos t - 1

/-- The derivative numerator is smooth. -/
private theorem numerator_contDiff (δ : ℝ) : ContDiff ℝ ∞ (numerator δ) :=
  (contDiff_const.mul contDiff_cos).sub contDiff_const

/-- All derivatives of the numerator are bounded by 3. -/
theorem numerator_derivative_bound (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (n : ℕ) (t : ℝ) : |iteratedDeriv n (numerator δ) t| ≤ 3 := by
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero]
    dsimp [numerator]
    have ht := abs_cos_le_one t
    have h : |(1 + δ) * cos t - 1| ≤ |(1 + δ) * cos t| + |(1 : ℝ)| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + δ by positivity), abs_one] at h
    nlinarith
  | succ n =>
    have he : numerator δ = fun t ↦ (-1 : ℝ) + (1 + δ) * cos t := by
      funext t
      dsimp [numerator]
      ring
    rw [he, iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field,
      abs_mul, abs_of_nonneg (show 0 ≤ 1 + δ by positivity)]
    have h := mul_le_mul_of_nonneg_left (abs_iteratedDeriv_cos_le_one (n + 1) t)
      (show 0 ≤ 1 + δ by positivity)
    nlinarith

/-- Gevrey bound `|f_δ⁽ⁿ⁾| ≤ 100 δ⁻² (40 δ⁻²)ⁿ (n!)²`, the estimate of (3.4). -/
theorem profile_gevrey (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) (t : ℝ) :
    |iteratedDeriv n (profile δ) t| ≤
      (100 * (δ ^ 2)⁻¹) * majorant (40 * (δ ^ 2)⁻¹) 0 n := by
  have hA : 1 ≤ (δ ^ 2)⁻¹ := by
    apply (one_le_inv₀ (sq_pos_of_pos hδ)).2
    nlinarith
  have hB : 1 ≤ 40 * (δ ^ 2)⁻¹ := by linarith
  have hBi : 0 ≤ 40 * (δ ^ 2)⁻¹ := by linarith
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, majorant, Nat.add_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    have hp := arctan_lt_pi_div_two (sin t / (1 + δ - cos t))
    have hm := neg_pi_div_two_lt_arctan (sin t / (1 + δ - cos t))
    rw [abs_le]
    dsimp [profile]
    constructor <;> nlinarith [pi_le_four]
  | succ n =>
    have hn (k : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ k (numerator δ) x‖ ≤
        3 * majorant (40 * (δ ^ 2)⁻¹) 0 k := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      have hp : 1 ≤ (40 * (δ ^ 2)⁻¹) ^ k := one_le_pow₀ hB
      have hf : (1 : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
        have hh : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
        nlinarith
      have hb := numerator_derivative_bound δ hδ.le hδ1 k x
      dsimp [majorant]
      nlinarith
    have hi (k : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ k (fun t ↦ (denominator δ t)⁻¹) x‖ ≤
        (10 * (δ ^ 2)⁻¹) * majorant (40 * (δ ^ 2)⁻¹) 0 k := by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
        denominator_inverse_bound δ hδ hδ1 k x
    have hp := product_bound (numerator δ) (fun t ↦ (denominator δ t)⁻¹)
      (numerator_contDiff δ) ((denominator_contDiff δ).inv (fun t ↦ (denominator_pos δ hδ t).ne'))
      (40 * (δ ^ 2)⁻¹) 3 (10 * (δ ^ 2)⁻¹) hBi (by norm_num) (by positivity) hn hi n t
    have he : deriv (profile δ) = fun t ↦ numerator δ t * (denominator δ t)⁻¹ := by
      funext t
      rw [profile_deriv δ hδ]
      rfl
    rw [iteratedDeriv_succ', he]
    have hm : majorant (40 * (δ ^ 2)⁻¹) 0 n ≤ majorant (40 * (δ ^ 2)⁻¹) 0 (n + 1) := by
      unfold majorant
      apply mul_le_mul
      · exact pow_le_pow_right₀ hB (by omega)
      · gcongr; omega
      · positivity
      · positivity
    have hp' : |iteratedDeriv n (fun t ↦ numerator δ t * (denominator δ t)⁻¹) t| ≤
        (90 * (δ ^ 2)⁻¹) * majorant (40 * (δ ^ 2)⁻¹) 0 n := by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
        show (3 : ℝ) * 3 * (10 * (δ ^ 2)⁻¹) = 90 * (δ ^ 2)⁻¹ by ring] using hp
    exact hp'.trans (mul_le_mul (by nlinarith) hm (majorant_nonneg _ hBi _ _)
      (by positivity))

end Euler.PeriodicProfile

end

end
