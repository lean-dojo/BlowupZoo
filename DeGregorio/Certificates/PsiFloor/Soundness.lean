/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.PsiFloor.Integers
public import PDE.Analysis.Approximation.Splines.HermiteSign

/-!
# Soundness of the integer derivative-weight margin

The six integer controls decode to the exact polynomial margin on a closed
physical panel. The certified slope enclosure transfers this lower margin
to the canonical exact spline, including all panel knots.
-/

@[expose] public section

noncomputable section

open Set Polynomial
open scoped BigOperators

namespace DeGregorio.Profiles.PsiFloorCertificate

open GlobalReplay CAS.Splines

private theorem marginNumerator_cast (i a b da db d : ℤ) (k : Fin 6) :
    ((marginNumerator i a b da db d k : ℤ) : ℝ) =
      marginNumerator (i : ℝ) (a : ℝ) (b : ℝ) (da : ℝ) (db : ℝ) (d : ℝ) k := by
  fin_cases k <;> simp [marginNumerator]

private theorem marginNumerator_real (i a b da db d z : ℝ) (hd : d ≠ 0) :
    5120000000 * d *
      (100 * ((i + z) / 800) * (100 - ((i + z) / 800) ^ 2) +
        97 * (100 + ((i + z) / 800) ^ 2) *
          hermiteValue (1 / 800) (a / d) (b / d) (da / d) (db / d) z) =
      ∑ k : Fin 6, marginNumerator i a b da db d k *
        (bernsteinPolynomial ℝ 5 k).eval z := by
  have hpoly (i a b da db d z : ℝ) :
      (∑ k : Fin 6, marginNumerator i a b da db d k *
        (bernsteinPolynomial ℝ 5 k).eval z) =
      5120000000 * (100 * ((i + z) / 800) * (100 - ((i + z) / 800) ^ 2) * d +
        97 * (100 + ((i + z) / 800) ^ 2) * hermiteValue (1 / 800) a b da db z) := by
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
    norm_num [marginNumerator, hermiteValue, Nat.choose]
    cas
  have hscale (a b da db d z : ℝ) (hd : d ≠ 0) :
      d * hermiteValue (1 / 800) (a / d) (b / d) (da / d) (db / d) z =
        hermiteValue (1 / 800) a b da db z := by
    unfold hermiteValue
    cas using hd
  rw [hpoly]
  have h := hscale a b da db d z hd
  calc
    _ = 5120000000 *
        (100 * ((i + z) / 800) * (100 - ((i + z) / 800) ^ 2) * d +
          97 * (100 + ((i + z) / 800) ^ 2) *
            (d * hermiteValue (1 / 800) (a / d) (b / d) (da / d) (db / d) z)) := by ring
    _ = _ := by rw [h]

/-- Decoding the integer controls gives the exact degree-five margin,
with the positive scale `10*800³*2^66`. -/
private theorem marginNumerator_identity (i : ℕ) (a b da db : ℤ) (z : ℝ) :
    5120000000 * (denominator : ℝ) *
      (100 * (((i : ℝ) + z) / 800) * (100 - (((i : ℝ) + z) / 800) ^ 2) +
        97 * (100 + (((i : ℝ) + z) / 800) ^ 2) *
          hermiteValue (1 / 800) ((a : ℝ) / denominator) ((b : ℝ) / denominator)
            ((da : ℝ) / denominator) ((db : ℝ) / denominator) z) =
      ∑ k : Fin 6, ((marginNumerator (i : ℤ) a b da db denominator k : ℤ) : ℝ) *
        (bernsteinPolynomial ℝ 5 k).eval z := by
  simp_rw [marginNumerator_cast]
  simpa only [Int.cast_natCast] using
    marginNumerator_real (i : ℝ) (a : ℝ) (b : ℝ) (da : ℝ) (db : ℝ)
      (denominator : ℝ) z (by norm_num [denominator])

/-- Six checked integer controls certify the whole closed normalized panel. -/
theorem margin_nonneg_of_integer (i : ℕ) (h : PanelCheck i)
    {z : ℝ} (hz : z ∈ Icc 0 1) :
    0 ≤ 100 * (((i : ℝ) + z) / 800) * (100 - (((i : ℝ) + z) / 800) ^ 2) +
      97 * (100 + (((i : ℝ) + z) / 800) ^ 2) *
        hermiteValue (1 / 800)
          ((valueInteger i : ℝ) / denominator) ((valueInteger (i + 1) : ℝ) / denominator)
          (((slopeInteger i - residualBudget : ℤ) : ℝ) / denominator)
          (((slopeInteger (i + 1) + residualBudget : ℤ) : ℝ) / denominator) z := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num [denominator] :
    (0 : ℝ) < 5120000000 * denominator)
  rw [marginNumerator_identity]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (by exact_mod_cast h k)
    (bernsteinPolynomial_eval_nonneg 5 k hz.1 hz.2)

end DeGregorio.Profiles.PsiFloorCertificate
