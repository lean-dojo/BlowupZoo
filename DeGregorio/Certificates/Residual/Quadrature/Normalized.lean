/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Continuum.Quadrature.CellRange

/-!
# Residual quadrature after removing an endpoint factor

If `f x = (x - z)^k * g x` inside a cell, its weighted square agrees there with
`g²`. A continuous extension of `g` supplies both integrability and range
quadrature, including a cell whose endpoint is `z`. No positive lower bound for
the vanishing denominator is needed.

The five residual integrands use `k = 0` for unweighted squares, `k = 1` for
`F²/(x-10)²` and `F'²/x²`, and `k = 2` for `F²/x⁴`. The factorization and a
certified range of the normalized function are hypotheses.
-/

@[expose] public section

open MeasureTheory Set CAS.Continuum RationalInterval

namespace DeGregorio.Certificates.Residual

/-- Cancellation of a proved vanishing factor away from its zero. -/
theorem normalizedResidualSquare_eq {f g : ℝ → ℝ} {z x : ℝ} {k : ℕ}
    (hx : x ≠ z) (hf : f x = (x - z) ^ k * g x) :
    f x ^ 2 / (x - z) ^ (2 * k) = g x ^ 2 := by
  rw [hf, mul_pow, Nat.mul_comm 2 k, pow_mul]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ (sub_ne_zero.mpr hx)))

/-- A cell avoiding the zero in its interior has the normalized square integrand. -/
private theorem normalizedResidualSquare_eqOn {f g : ℝ → ℝ} {X : RationalInterval}
    {z : ℝ} {k : ℕ} (hz : z ≤ X.lo ∨ (X.hi : ℝ) ≤ z)
    (hf : ∀ x ∈ Ioo (X.lo : ℝ) X.hi, f x = (x - z) ^ k * g x) :
    EqOn (fun x ↦ f x ^ 2 / (x - z) ^ (2 * k)) (fun x ↦ g x ^ 2)
      (uIoo (X.lo : ℝ) X.hi) := by
  rw [uIoo_of_le (Rat.cast_le.mpr X.hle)]
  intro x hx
  have hne : x ≠ z := by
    rcases hz with hz | hz
    · exact (hz.trans_lt hx.1).ne'
    · exact (hx.2.trans_le hz).ne
  exact normalizedResidualSquare_eq hne (hf x hx)

/-- Endpoint factorization turns a singular weighted square into an ordinary integral. -/
theorem intervalIntegrable_normalizedResidualSquare {f g : ℝ → ℝ} {X : RationalInterval}
    {z : ℝ} {k : ℕ} (hz : z ≤ X.lo ∨ (X.hi : ℝ) ≤ z)
    (hg : ContinuousOn g (Icc (X.lo : ℝ) X.hi))
    (hf : ∀ x ∈ Ioo (X.lo : ℝ) X.hi, f x = (x - z) ^ k * g x) :
    IntervalIntegrable (fun x ↦ f x ^ 2 / (x - z) ^ (2 * k))
      volume (X.lo : ℝ) X.hi := by
  have hg' : IntervalIntegrable (fun x ↦ g x ^ 2) volume (X.lo : ℝ) X.hi :=
    (by simpa only [uIcc_of_le (Rat.cast_le.mpr X.hle)] using hg.fun_pow 2 :
      ContinuousOn (fun x ↦ g x ^ 2) (uIcc (X.lo : ℝ) X.hi)).intervalIntegrable
  exact hg'.congr_uIoo (normalizedResidualSquare_eqOn hz hf).symm

end DeGregorio.Certificates.Residual
