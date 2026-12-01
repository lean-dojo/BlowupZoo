/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.SplineConvolution

/-!
# Certified centered logarithmic moments

The four cubic moments are exact linear combinations of logarithmic primitives
at the two panel endpoints. Their interval evaluation reuses the global table
of odd mesh distances. Negative distances follow by parity, so the same 16000
table addresses suffice for both convolution directions.
-/

@[expose] public section

open MeasureTheory PDE.Analysis CAS.Continuum RationalInterval
open CAS.Analysis
open scoped Polynomial

namespace DeGregorio.Certificates.Residual

/-- Coefficients of a monomial translated to the logarithmic singularity. -/
def momentTranslationCoefficients (r : Fin 4) (d : ℚ) (s : Fin 4) : ℚ :=
  (r.val.choose s.val : ℚ) * (-d) ^ (r.val - s.val)

/-- The binomial expansion is valid for each degree used by the cubic profile. -/
private theorem momentTranslationCoefficients_sound (r : Fin 4) (d : ℚ) (t : ℝ) :
    t ^ r.val = ∑ s : Fin 4, (momentTranslationCoefficients r d s : ℝ) *
      (t + (d : ℝ)) ^ s.val := by
  fin_cases r <;> norm_num [momentTranslationCoefficients, Fin.sum_univ_succ, Nat.choose] <;> cas

/-- Closed endpoint formula, including the panel containing the logarithmic singularity. -/
private theorem centeredLogMoment_eq_primitives (w d : ℚ) (r : Fin 4) :
    centeredLogMoment w r.val d =
      ∑ s : Fin 4, (momentTranslationCoefficients r d s : ℝ) *
        (logMonomialPrimitive s.val ((w : ℝ) + d) -
          logMonomialPrimitive s.val (-(w : ℝ) + d)) := by
  have hp :
      centeredLogMoment w r.val d =
        polynomialLogPanel (Polynomial.X ^ r.val) (-(w : ℝ)) w (-d) := by
    rw [← integral_polynomial_mul_log_sub]
    simp only [centeredLogMoment, Polynomial.eval_pow, Polynomial.eval_X,
      show ∀ t : ℝ, -(d : ℝ) - t = -(t + d) by intro t; cas, Real.log_neg_eq_log]
  rw [hp, polynomialLogPanel_eq_sum_of_eval _ _ _ _ _
    (fun t ↦ by simpa using momentTranslationCoefficients_sound r d t)]
  simp only [sub_neg_eq_add]

/-- Reflection changes the sign exactly for odd monomial degree. -/
private theorem centeredLogMoment_neg (w d : ℝ) (r : ℕ) :
    centeredLogMoment w r (-d) = (-1 : ℝ) ^ r * centeredLogMoment w r d := by
  have he (t : ℝ) :
      (-t) ^ r * Real.log (-t - d) = (-1 : ℝ) ^ r * (t ^ r * Real.log (t + d)) := by
    rw [show -t - d = -(t + d) by cas, Real.log_neg_eq_log, neg_eq_neg_one_mul, mul_pow]
    ring
  have h := intervalIntegral.integral_comp_neg
    (f := fun t : ℝ ↦ t ^ r * Real.log (t - d)) (a := -w) (b := w)
  simp only [neg_neg, he, intervalIntegral.integral_const_mul] at h
  simpa only [centeredLogMoment, sub_eq_add_neg] using h.symm

/-- The logarithm coefficient in a centered moment primitive. -/
def momentLogCoefficient (r : Fin 4) (w d : ℚ) : ℚ :=
  (w ^ (r.val + 1) - (-d) ^ (r.val + 1)) / (r.val + 1)

/-- The polynomial part of the endpoint difference, after exact cancellation. -/
def momentPolynomialPart (r : Fin 4) (w d : ℚ) : ℚ :=
  ![-2 * w, d * w, -2 * d ^ 2 * w / 3 - 2 * w ^ 3 / 9,
    d ^ 3 * w / 2 + d * w ^ 3 / 6] r

/-- Collecting equal endpoint logarithms gives a two-log formula at every distance. -/
theorem centeredLogMoment_eq_two_logs (w d : ℚ) (r : Fin 4) :
    centeredLogMoment w r.val d =
      (momentLogCoefficient r w d : ℝ) * Real.log ((w : ℝ) + d) -
      (momentLogCoefficient r (-w) d : ℝ) * Real.log (-(w : ℝ) + d) +
      (momentPolynomialPart r w d : ℝ) := by
  rw [centeredLogMoment_eq_primitives]
  fin_cases r <;>
    norm_num [momentTranslationCoefficients, Fin.sum_univ_succ, Nat.choose,
      logMonomialPrimitive, momentLogCoefficient, momentPolynomialPart] <;> cas

/-- The lower endpoint of a nonnegative-distance moment uses the preceding odd argument. -/
def momentLeftLogIndex (i : Fin 16000) : Fin 16000 := ⟨i.val - 1, by omega⟩

/-- Reflection of the uniform-mesh kernel is determined by its monomial degree. -/
theorem logMoment_neg (r : ℕ) (d : ℤ) :
    logMoment r (-d) = (-1 : ℝ) ^ r * logMoment r d := by
  simpa only [logMoment, Int.cast_neg, neg_div] using
    centeredLogMoment_neg (1 / 1600) ((d : ℝ) / 800) r

end DeGregorio.Certificates.Residual
