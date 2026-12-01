/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.QuadraticModel
public import Mathlib.Algebra.Order.Floor.Semiring
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.QuadraticModel
public meta import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The total error budget for the quadratic residual model

Each panel contributes the square of its error slope times `h³/12`. Rounding
each contribution upward to a multiple of `10⁻²⁴` lets us add integers instead
of accumulating thousands of unrelated rational denominators. The kernel
checks the resulting finite sum; the rounding inequality applies to every row.
-/

@[expose] public section

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- An upward-rounded error contribution, in units of `10⁻²⁴`. -/
def modelErrorUnits (i : Fin 3999) : ℕ :=
  ⌈(normalizedErrorSlope (3999 - i.val)) ^ 2 / (12 * 800 ^ 3) * 10 ^ 24⌉₊

/-- Exact integer summation certifies the total rounded budget. -/
private theorem modelErrorUnits_sum_le :
    (∑ i : Fin 3999, modelErrorUnits i) ≤ 12500000000000 := by
  cega [fast]

/-- Upward rounding preserves the analytic error bound on each panel. -/
private theorem normalizedErrorSlope_sq_le_units (i : Fin 3999) :
    (normalizedErrorSlope (3999 - i.val) : ℝ) ^ 2 / (12 * 800 ^ 3) ≤
      (modelErrorUnits i : ℝ) / 10 ^ 24 := by
  have h : (normalizedErrorSlope (3999 - i.val)) ^ 2 / (12 * 800 ^ 3) * 10 ^ 24 ≤
      (modelErrorUnits i : ℚ) := Nat.le_ceil _
  have hr : (normalizedErrorSlope (3999 - i.val) : ℝ) ^ 2 /
      (12 * 800 ^ 3) * 10 ^ 24 ≤ (modelErrorUnits i : ℝ) := by exact_mod_cast h
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 24)).mpr hr

/-- The sum of all ordinary right-panel error integrals is at most `1.25 · 10⁻¹¹`. -/
theorem normalizedErrorSlope_sq_sum_le :
    (∑ i : Fin 3999,
      (normalizedErrorSlope (3999 - i.val) : ℝ) ^ 2 / (12 * 800 ^ 3)) ≤
        125 / 10 ^ 13 := by
  calc
    _ ≤ ∑ i : Fin 3999, (modelErrorUnits i : ℝ) / 10 ^ 24 :=
      Finset.sum_le_sum fun i _ ↦ normalizedErrorSlope_sq_le_units i
    _ = ((∑ i : Fin 3999, modelErrorUnits i : ℕ) : ℝ) / 10 ^ 24 := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ (12500000000000 : ℝ) / 10 ^ 24 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr modelErrorUnits_sum_le) (by positivity)
    _ = _ := by norm_num

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
