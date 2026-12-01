/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# The quadratic scale recurrence

Convergence estimates for the quadratic scale recurrence of (5.3) in the Euler paper. The
sequence is reindexed so that `x 0 = x_{J-1}` and `x (n+1) = (J+n)^2 x n`; hence `J+n` is the
stage index `j` of §5.2. Every fixed power of `j`, also multiplied by `|log x|` or `log j`, is
summable against `1/x`, and `exp (-b x_n / j^A)` is summable for every real exponent `A`,
also after a relative error that vanishes against `x_n / j^A`.

## Main results

* `Euler.Scale.quadratic_growth_pos`, `Euler.Scale.quadratic_growth_one_le`: positivity and
  `1 ≤ x n`.
* `Euler.Scale.polynomial_over_growth_summable`: summability of `j^A / x_n`.
* `Euler.Scale.abs_log_growth_le`: `|log x_n| ≤ (|log x_0| + 2) j^2`.
* `Euler.Scale.polynomial_log_over_growth_summable`,
  `Euler.Scale.polynomial_stage_log_over_growth_summable`: the logarithmic variants.
* `Euler.Scale.exponential_decay_real_power_summable`: summability of `exp (-b x_n / j^A)`.
* `Euler.Scale.perturbed_exponential_decay_summable`: the same with a vanishing relative error.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 15.1.
-/

public section

noncomputable section

section

namespace Euler.Scale

open Filter
open scoped Topology

/-- Positivity propagates through the scale recurrence from any positive initial scale. -/
theorem quadratic_growth_pos (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    ∀ n, 0 < x n := by
  intro n
  induction n with
  | zero => exact hx0
  | succ n ih =>
      rw [hx]
      positivity

/-- The reciprocal of the stage index tends to zero. -/
theorem stage_inv_tendsto_zero (J : ℕ) :
    Tendsto (fun n : ℕ ↦ (((J + n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
  simpa only [Nat.add_comm] using
    ((tendsto_add_atTop_iff_nat J).2
      (tendsto_inv_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0)))

/-- Every fixed polynomial in the stage index divided by the scale is summable. -/
theorem polynomial_over_growth_summable (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A : ℕ) : Summable (fun n ↦ ((J + n : ℕ) : ℝ) ^ A / x n) := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hjp : ∀ n, (0 : ℝ) < (J + n : ℕ) := by
    intro n
    exact_mod_cast (show 0 < J + n by omega)
  have hlim : Tendsto
      (fun n : ℕ ↦ (1 + (((J + n : ℕ) : ℝ))⁻¹) ^ A *
        ((((J + n : ℕ) : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add (stage_inv_tendsto_zero J)).pow A).mul
      ((stage_inv_tendsto_zero J).pow 2)
    simpa using h
  apply summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num)
  · exact Eventually.of_forall fun n ↦ ne_of_gt (div_pos (pow_pos (hjp n) _) (hxp n))
  · apply hlim.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (hjp (n + 1)).le _) (hxp (n + 1)).le),
      Real.norm_of_nonneg (div_nonneg (pow_nonneg (hjp n).le _) (hxp n).le), hx]
    have hj : (((J + (n + 1) : ℕ) : ℝ)) = ((J + n : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hj]
    have hi : 1 + (((J + n : ℕ) : ℝ))⁻¹ =
        (((J + n : ℕ) : ℝ) + 1) / ((J + n : ℕ) : ℝ) := by
      field_simp [ne_of_gt (hjp n)]
    rw [hi, div_pow]
    field_simp [ne_of_gt (hjp n), ne_of_gt (hxp n)]

/-- The elementary majorization `exp (-t) ≤ 1/t` for `t > 0`. -/
private theorem exp_neg_le_reciprocal (t : ℝ) (ht : 0 < t) :
    Real.exp (-t) ≤ 1 / t := by
  have he : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le ht he

/-- Every exponential decay in a scale divided by a fixed natural power is summable. -/
theorem exponential_decay_summable (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A : ℕ) (b : ℝ) (hb : 0 < b) :
    Summable (fun n ↦ Real.exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A))) := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hs := (polynomial_over_growth_summable J hJ x hx0 hx A).mul_left (1 / b)
  apply hs.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
  intro n
  have hj : (0 : ℝ) < (J + n : ℕ) := by exact_mod_cast (show 0 < J + n by omega)
  have ht : 0 < b * (x n / ((J + n : ℕ) : ℝ) ^ A) :=
    mul_pos hb (div_pos (hxp n) (pow_pos hj _))
  calc
    _ = Real.exp (-(b * (x n / ((J + n : ℕ) : ℝ) ^ A))) := by congr 1; ring
    _ ≤ 1 / (b * (x n / ((J + n : ℕ) : ℝ) ^ A)) := exp_neg_le_reciprocal _ ht
    _ = (1 / b) * (((J + n : ℕ) : ℝ) ^ A / x n) := by field_simp

/-- The same decay conclusion holds for every real power, including `7/2`. -/
private theorem exponential_decay_real_power_summable (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A b : ℝ) (hb : 0 < b) :
    Summable (fun n ↦ Real.exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt A
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  apply (exponential_decay_summable J hJ x hx0 hx N b hb).of_nonneg_of_le
    (fun _ ↦ (Real.exp_pos _).le)
  intro n
  have hj : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
  have hjp : (0 : ℝ) < (J + n : ℕ) := lt_of_lt_of_le zero_lt_one hj
  have hpow : ((J + n : ℕ) : ℝ) ^ A ≤ ((J + n : ℕ) : ℝ) ^ N := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hj hN.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left
    (div_le_div_of_nonneg_left (hxp n).le (Real.rpow_pos_of_pos hjp A) hpow) (by linarith)

/-- The logarithm of the rapidly growing scale still has a quadratic polynomial bound. -/
private theorem abs_log_growth_le (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    ∀ n, |Real.log (x n)| ≤ (|Real.log (x 0)| + 2) * ((J + n : ℕ) : ℝ) ^ 2 := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  intro n
  induction n with
  | zero =>
      simp only [Nat.add_zero]
      have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
      have hJ2 : (1 : ℝ) ≤ (J : ℝ) ^ 2 := one_le_pow₀ hJr
      calc
        _ ≤ |Real.log (x 0)| + 2 := by linarith
        _ ≤ _ := by
          simpa using mul_le_mul_of_nonneg_left hJ2 (by positivity : 0 ≤ |Real.log (x 0)| + 2)
  | succ n ih =>
      have hj1 : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
      have hjp : (0 : ℝ) < (J + n : ℕ) := lt_of_lt_of_le zero_lt_one hj1
      have hlogle : Real.log ((J + n : ℕ) : ℝ) ≤ (J + n : ℕ) :=
        (Real.log_le_sub_one_of_pos hjp).trans (by linarith)
      have hjnext : (((J + (n + 1) : ℕ) : ℝ)) = ((J + n : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hx, Real.log_mul (pow_ne_zero _ hjp.ne') (hxp n).ne', Real.log_pow]
      calc
        _ ≤ |(2 : ℝ) * Real.log ((J + n : ℕ) : ℝ)| + |Real.log (x n)| := abs_add_le _ _
        _ = 2 * Real.log ((J + n : ℕ) : ℝ) + |Real.log (x n)| := by
          rw [abs_of_nonneg (by positivity)]
        _ ≤ 2 * ((J + n : ℕ) : ℝ) +
            (|Real.log (x 0)| + 2) * ((J + n : ℕ) : ℝ) ^ 2 := by linarith
        _ ≤ _ := by
          rw [hjnext]
          nlinarith [abs_nonneg (Real.log (x 0)),
            mul_nonneg (abs_nonneg (Real.log (x 0))) hjp.le]

/-- Every polynomial weight times `|log x|/x` is summable. -/
theorem polynomial_log_over_growth_summable (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A : ℕ) : Summable (fun n ↦ ((J + n : ℕ) : ℝ) ^ A * |Real.log (x n)| / x n) := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hs := (polynomial_over_growth_summable J hJ x hx0 hx (A + 2)).mul_left
    (|Real.log (x 0)| + 2)
  apply hs.of_nonneg_of_le
    (fun n ↦ div_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (hxp n).le)
  intro n
  have h := mul_le_mul_of_nonneg_left (abs_log_growth_le J hJ x hx0 hx n)
    (show 0 ≤ ((J + n : ℕ) : ℝ) ^ A by positivity)
  have hd := div_le_div_of_nonneg_right h (hxp n).le
  simpa only [pow_add, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hd

/-- The logarithm of the stage index is also harmless in every polynomially weighted scale sum. -/
theorem polynomial_stage_log_over_growth_summable (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A : ℕ) :
    Summable (fun n ↦ ((J + n : ℕ) : ℝ) ^ A * Real.log ((J + n : ℕ) : ℝ) / x n) := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hj1 : ∀ n, (1 : ℝ) ≤ (J + n : ℕ) := by
    intro n
    exact_mod_cast (show 1 ≤ J + n by omega)
  apply (polynomial_over_growth_summable J hJ x hx0 hx (A + 1)).of_nonneg_of_le
  · intro n
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (hj1 n))) (hxp n).le
  · intro n
    have hjp : (0 : ℝ) < (J + n : ℕ) := lt_of_lt_of_le zero_lt_one (hj1 n)
    have hl : Real.log ((J + n : ℕ) : ℝ) ≤ (J + n : ℕ) :=
      (Real.log_le_sub_one_of_pos hjp).trans (by linarith)
    simpa only [pow_succ] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (show 0 ≤ ((J + n : ℕ) : ℝ) ^ A by positivity)) (hxp n).le

/-- A starting scale at least one stays at least one. -/
theorem quadratic_growth_one_le (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 1 ≤ x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    ∀ n, 1 ≤ x n := by
  intro n
  induction n with
  | zero => exact hx0
  | succ n ih =>
      rw [hx]
      have hj : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj) ih

/-- Exponential scale decay remains summable after a quantitatively vanishing relative error. -/
theorem perturbed_exponential_decay_summable (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A b : ℝ) (hb : 0 < b) (e : ℕ → ℝ)
    (he : Tendsto (fun n ↦ e n / (x n / ((J + n : ℕ) : ℝ) ^ A)) atTop (𝓝 0)) :
    Summable (fun n ↦ Real.exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A) + e n)) := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hb2 : 0 < b / 2 := by linarith
  have hs := exponential_decay_real_power_summable J hJ x hx0 hx A (b / 2) hb2
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [he.eventually_le_const hb2] with n hn
  have hj : (0 : ℝ) < (J + n : ℕ) := by exact_mod_cast (show 0 < J + n by omega)
  have hy : 0 < x n / ((J + n : ℕ) : ℝ) ^ A := div_pos (hxp n) (Real.rpow_pos_of_pos hj A)
  have herror := (div_le_iff₀ hy).mp hn
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  linarith

end Euler.Scale

end

end
