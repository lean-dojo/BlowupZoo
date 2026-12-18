/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.BaseScales
import Euler.Construction.Scales.Recurrence
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric control of the exponential stage costs

Once the first stage `J` satisfies `2^(A+1) ≤ J²`, the rescaled scales `x_n / (J+n)^A` at
least double at every step. Every exponential cost `exp (-b x_n / (J+n)^A)` is then dominated
by an explicit geometric series whose ratio depends only on the first scale, so the total
cost tends to zero as the base scale `x0` of (5.3) grows. §5.5 of the Euler paper uses these
sums with the stage costs (5.15) and (5.16).

## Main results

* `Euler.PacketUniformScaleSums.polynomial_scale_doubles`: the rescaled scales double.
* `Euler.PacketUniformScaleSums.source_exponential_geometric_majorant`: the termwise geometric
  majorant.
* `Euler.PacketUniformScaleSums.source_exponential_tsum_bound`: the bound `r / (1 - r)` for
  the total cost.
* `Euler.PacketUniformScaleSums.source_exponential_bound_tendsto_zero`: `r / (1 - r) → 0` as
  `x0 → ∞`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

section

open Filter
open scoped Topology

namespace Euler.PacketUniformScaleSums

open Real Euler.Scale

/-- Once the initial stage dominates the fixed polynomial exponent,
the rescaled quadratic sequence grows by at least a factor two at every step. -/
private theorem polynomial_scale_doubles
    (J A : ℕ) (hJ : 1 ≤ J) (hJA : (2 : ℝ) ^ (A + 1) ≤ (J : ℝ) ^ 2)
    (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) (n : ℕ) :
    2 * (x n / ((J + n : ℕ) : ℝ) ^ A) ≤ x (n + 1) / ((J + (n + 1) : ℕ) : ℝ) ^ A := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hj1 : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
  have hj : (0 : ℝ) < (J + n : ℕ) := by linarith
  have hJj : (J : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show J ≤ J + n by omega)
  have hJ₀ : (0 : ℝ) ≤ J := by positivity
  have hpower : (2 : ℝ) ^ (A + 1) ≤ ((J + n : ℕ) : ℝ) ^ 2 :=
    hJA.trans (pow_le_pow_left₀ hJ₀ hJj 2)
  have hn : ((J + (n + 1) : ℕ) : ℝ) = ((J + n : ℕ) : ℝ) + 1 := by push_cast; ring
  have hden : (((J + n : ℕ) : ℝ) + 1) ^ A ≤ (2 : ℝ) ^ A * ((J + n : ℕ) : ℝ) ^ A := by
    have hh := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (J + n : ℕ) + 1)
      (by linarith : ((J + n : ℕ) : ℝ) + 1 ≤ 2 * ((J + n : ℕ) : ℝ)) A
    simpa only [mul_pow] using hh
  rw [hx, hn]
  calc
    2 * (x n / ((J + n : ℕ) : ℝ) ^ A) ≤
        (((J + n : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ A) * (x n / ((J + n : ℕ) : ℝ) ^ A) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (hxp n).le (pow_nonneg hj.le A))
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ A)).2
      simpa only [pow_succ, mul_comm] using hpower
    _ = (((J + n : ℕ) : ℝ) ^ 2 * x n) / ((2 : ℝ) ^ A * ((J + n : ℕ) : ℝ) ^ A) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (hxp n).le)
      (by positivity : 0 < (((J + n : ℕ) : ℝ) + 1) ^ A) hden

/-- The entire positive exponent sequence is bounded below by its first
term times `2^n`, uniformly in the initial scale. -/
theorem polynomial_scale_geometric_lower
    (J A : ℕ) (hJ : 1 ≤ J) (hJA : (2 : ℝ) ^ (A + 1) ≤ (J : ℝ) ^ 2)
    (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    ∀ n, (2 : ℝ) ^ n * (x 0 / (J : ℝ) ^ A) ≤ x n / ((J + n : ℕ) : ℝ) ^ A := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hh := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 2)
      have hd := polynomial_scale_doubles J A hJ hJA x hx0 hx n
      rw [pow_succ]
      nlinarith only [hh, hd]

/-- The stage count is at most a power of two: `n + 1 ≤ 2^n`. -/
private theorem stage_count_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  exact_mod_cast n.lt_two_pow_self

/-- Every term of the exponential cost series is bounded by one
explicit geometric series whose ratio depends only on the first scale. -/
private theorem source_exponential_geometric_majorant
    (J A : ℕ) (hJ : 1 ≤ J) (hJA : (2 : ℝ) ^ (A + 1) ≤ (J : ℝ) ^ 2)
    (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (b : ℝ) (hb : 0 < b) (n : ℕ) :
    exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A)) ≤
      exp (-b * (x 0 / (J : ℝ) ^ A)) * exp (-b * (x 0 / (J : ℝ) ^ A)) ^ n := by
  have hJp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hd := polynomial_scale_geometric_lower J A hJ hJA x hx0 hx n
  have hn := mul_le_mul_of_nonneg_right (stage_count_le_two_pow n)
    (div_nonneg hx0.le (pow_nonneg hJp.le A))
  have he : -b * (x n / ((J + n : ℕ) : ℝ) ^ A) ≤
      -b * (x 0 / (J : ℝ) ^ A) + (n : ℝ) * (-b * (x 0 / (J : ℝ) ^ A)) := by
    have hh := mul_le_mul_of_nonpos_left (hn.trans hd) (neg_nonpos.mpr hb.le)
    nlinarith only [hh]
  have hh := exp_le_exp.mpr he
  simpa only [exp_add, exp_natCast_mul] using hh

/-- The full exponential-cost sum has an explicit upper bound tending
to zero as the initial scale increases. -/
theorem source_exponential_tsum_bound
    (J A : ℕ) (hJ : 1 ≤ J) (hJA : (2 : ℝ) ^ (A + 1) ≤ (J : ℝ) ^ 2)
    (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (b : ℝ) (hb : 0 < b) :
    (∑' n, exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A))) ≤
      exp (-b * (x 0 / (J : ℝ) ^ A)) / (1 - exp (-b * (x 0 / (J : ℝ) ^ A))) := by
  have hJp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  let r := exp (-b * (x 0 / (J : ℝ) ^ A))
  have hr₀ : 0 ≤ r := (exp_pos _).le
  have hr : |r| < 1 := by
    rw [abs_of_nonneg hr₀]
    apply exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hb) (div_pos hx0 (pow_pos hJp A))
  have hgeom := (summable_geometric_of_abs_lt_one hr).mul_left r
  have hsum := exponential_decay_summable J hJ x hx0 hx A b hb
  have hh :=
    hsum.tsum_le_tsum (source_exponential_geometric_majorant J A hJ hJA x hx0 hx b hb) hgeom
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hr] at hh
  simpa only [r, div_eq_mul_inv] using hh

/-- The explicit geometric-series bound vanishes as `x₀` tends to infinity. -/
theorem source_exponential_bound_tendsto_zero (J A : ℕ) (hJ : 1 ≤ J)
    (b : ℝ) (hb : 0 < b) :
    Tendsto (fun X : ℝ ↦ exp (-b * (X / (J : ℝ) ^ A)) /
      (1 - exp (-b * (X / (J : ℝ) ^ A)))) atTop (𝓝 0) := by
  have hJp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hh := Euler.PacketBaseScales.exponential_decay 1 0 (b / (J : ℝ) ^ A) 0 0
    (div_pos hb (pow_pos hJp A))
  simp only [rpow_zero, one_mul, pow_zero, mul_one] at hh
  have hh' : Tendsto (fun X : ℝ ↦ exp (-b * (X / (J : ℝ) ^ A))) atTop (𝓝 0) := by grind
  have hd := hh'.div (tendsto_const_nhds.sub hh') (by norm_num : (1 : ℝ) - 0 ≠ 0)
  simp only [sub_zero, zero_div] at hd
  convert! hd using 1

end Euler.PacketUniformScaleSums

end

end
