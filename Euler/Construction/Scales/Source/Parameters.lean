/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module


import Euler.Construction.Scales.Recurrence

public import Euler.Construction.Scales.BaseGuardScales
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Elementary bounds on the stage parameters

The packet size parameter `P_j` of (5.10) is a fixed polynomial in the stage quantities `h_j`,
`h_{j-1}`, `δ_j⁻¹`, `x_j` and the inverse base horizon. Each of them is bounded by
`exp(c x_{j-1}/(j-1)³)` or by the polynomial factor `j²⁰ x_{j-1}¹⁰⁰⁰`. The exponent `x_{j-1}/(j-1)³`
dominates every stage exponent of (5.3) and (5.11) with power at least three. The polynomial factors
include the growing base core constant and the inverse time, and no quantity that depends on the
base scale `x₀` is treated as fixed. SymLean's `cas` does the power algebra for the inverse horizon.

## Main definitions

* `predecessorExponent`: the common exponent `x_{j-1}/(j-1)³`.
* `polynomialFactor`: the polynomial factor `j²⁰ x_{j-1}¹⁰⁰⁰`.

## Main results

* `monomial_le_polynomialFactor`: every monomial `jᵖ x_{j-1}^q` with `p ≤ 20` and `q ≤ 1000` is
  at most the polynomial factor.
* `previousFrequency_power_le`, `previousShear_le_exponential`, `shear_le_exponential`,
  `spike_inverse_le_exponential`: the exponential bounds on `k_{j-1}^c`, `h_{j-1}`, `h_j` and
  `δ_j⁻¹`.
* `inverse_time_le_factor`: the inverse base horizon is at most twice the polynomial factor.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.2 and 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.1 to 15.5.
-/

public section

noncomputable section

namespace Euler.PacketSourceParameterScales

open Real Euler.Scale Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence
  Euler.PacketBaseGuardScales

/-- The common exponent `x_{j-1}/(j-1)³` that dominates every stage exponent. -/
@[expose] def predecessorExponent (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  scaleSequence J X n/((J-1+n : ℕ) : ℝ)^3

/-- The polynomial factor `j²⁰ x_{j-1}¹⁰⁰⁰`. -/
@[expose] def polynomialFactor (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  ((J+n : ℕ) : ℝ)^20*(scaleSequence J X n)^1000

/-- For `x₀ ≥ 1` every term of the scale sequence is at least one. -/
theorem sequence_one_le (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 1 ≤ X) (n : ℕ) :
    1 ≤ scaleSequence J X n :=
  quadratic_growth_one_le J hJ (scaleSequence J X) hX (scaleSequence_succ J X) n

/-- The common exponent is nonnegative. -/
theorem predecessorExponent_nonneg (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 1 ≤ X) (n : ℕ) :
    0 ≤ predecessorExponent J X n := by
  have hx := zero_le_one.trans (sequence_one_le J hJ X hX n)
  unfold predecessorExponent
  positivity

/-- `exp(c · predecessorExponent)` is at least one for `c ≥ 0`. -/
theorem exponential_one_le (J : ℕ) (hJ : 1 ≤ J) (X c : ℝ) (hX : 1 ≤ X)
    (hc : 0 ≤ c) (n : ℕ) : 1 ≤ exp (c*predecessorExponent J X n) :=
  one_le_exp (mul_nonneg hc (predecessorExponent_nonneg J hJ X hX n))

/-- The polynomial factor is at least one. -/
theorem polynomialFactor_one (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 1 ≤ X) (n : ℕ) :
    1 ≤ polynomialFactor J X n := by
  have hj : (1 : ℝ) ≤ (J+n : ℕ) := by exact_mod_cast (show 1 ≤ J+n by omega)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj)
    (one_le_pow₀ (sequence_one_le J hJ X hX n))

/-- Every monomial `jᵖ x_{j-1}^q` with `p ≤ 20` and `q ≤ 1000` is at most the polynomial factor. -/
theorem monomial_le_polynomialFactor (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 1 ≤ X)
    (n p q : ℕ) (hp : p ≤ 20) (hq : q ≤ 1000) :
    ((J+n : ℕ) : ℝ)^p*(scaleSequence J X n)^q ≤ polynomialFactor J X n := by
  have hj : (1 : ℝ) ≤ (J+n : ℕ) := by exact_mod_cast (show 1 ≤ J+n by omega)
  have hx := sequence_one_le J hJ X hX n
  exact mul_le_mul (pow_le_pow_right₀ hj hp) (pow_le_pow_right₀ hx hq)
    (pow_nonneg (zero_le_one.trans hx) q) (pow_nonneg (zero_le_one.trans hj) 20)

/-- `x_{j-1}/(j-1)ᵖ` is at most the common exponent for `p ≥ 3`. -/
private theorem predecessor_power_le (J : ℕ) (hJ : 2 ≤ J) (X : ℝ) (hX : 1 ≤ X)
    (n p : ℕ) (hp : 3 ≤ p) :
    scaleSequence J X n/((J-1+n : ℕ) : ℝ)^p ≤ predecessorExponent J X n := by
  have hj : (1 : ℝ) ≤ (J-1+n : ℕ) := by exact_mod_cast (show 1 ≤ J-1+n by omega)
  have hx := zero_le_one.trans (sequence_one_le J (by omega) X hX n)
  exact div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_right₀ hj hp)

/-- `x_{j-1}/jᵖ` is at most the common exponent for `p ≥ 3`. -/
private theorem current_power_le (J : ℕ) (hJ : 2 ≤ J) (X : ℝ) (hX : 1 ≤ X)
    (n p : ℕ) (hp : 3 ≤ p) :
    scaleSequence J X n/((J+n : ℕ) : ℝ)^p ≤ predecessorExponent J X n := by
  have hj : (1 : ℝ) ≤ (J-1+n : ℕ) := by exact_mod_cast (show 1 ≤ J-1+n by omega)
  have hjn : ((J-1+n : ℕ) : ℝ) ≤ (J+n : ℕ) := by exact_mod_cast (show J-1+n ≤ J+n by omega)
  have hx := zero_le_one.trans (sequence_one_le J (by omega) X hX n)
  exact div_le_div_of_nonneg_left hx (by positivity)
    ((pow_le_pow_right₀ hj hp).trans (pow_le_pow_left₀ (zero_le_one.trans hj) hjn p))

/-- `k_{j-1}^c ≤ exp(c · predecessorExponent)` given the first-stage comparison. -/
theorem previousFrequency_power_le (J D : ℕ) (hJ : 2 ≤ J) (X c : ℝ)
    (hX : 1 ≤ X) (hc : 0 ≤ c)
    (hbase : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4)) (n : ℕ) :
    previousFrequency J D X n^c ≤ exp (c*predecessorExponent J X n) := by
  have hk := previousFrequency_le_normal J D (by omega) X hbase n
  have hx0 : 0 < X := zero_lt_one.trans_le hX
  calc
    _ ≤ (exp (scaleSequence J X n/((J-1+n : ℕ) : ℝ)^4))^c :=
      rpow_le_rpow (previousFrequency_pos J D hx0 n).le hk hc
    _ = exp (c*(scaleSequence J X n/((J-1+n : ℕ) : ℝ)^4)) := by
      rw [← exp_mul, mul_comm]
    _ ≤ _ := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (predecessor_power_le J hJ X hX n 4 (by decide)) hc)

/-- `h_{j-1} ≤ exp(predecessorExponent)` given the first-stage comparison. -/
theorem previousShear_le_exponential (J : ℕ) (hJ : 2 ≤ J) (X : ℝ) (hX : 1 ≤ X)
    (hbase : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7)) (n : ℕ) :
    previousShear J X n ≤ exp (predecessorExponent J X n) :=
  (previousShear_le_normal J (by omega) X hbase n).trans
    (exp_le_exp.mpr (predecessor_power_le J hJ X hX n 7 (by decide)))

/-- `h_j ≤ exp(predecessorExponent)`. -/
theorem shear_le_exponential (J : ℕ) (hJ : 2 ≤ J) (X : ℝ) (hX : 1 ≤ X) (n : ℕ) :
    shear J X n ≤ exp (predecessorExponent J X n) :=
  exp_le_exp.mpr (current_power_le J hJ X hX n 5 (by decide))

/-- `δ_j⁻¹ ≤ exp(predecessorExponent)`. -/
theorem spike_inverse_le_exponential (J : ℕ) (hJ : 2 ≤ J) (X : ℝ) (hX : 1 ≤ X) (n : ℕ) :
    (spike J X n)⁻¹ ≤ exp (predecessorExponent J X n) := by
  unfold spike
  rw [← exp_neg]
  have he : -(-scaleSequence J X n/((J+n : ℕ) : ℝ)^3)=
      scaleSequence J X n/((J+n : ℕ) : ℝ)^3 := by ring
  rw [he]
  exact exp_le_exp.mpr (current_power_le J hJ X hX n 3 le_rfl)

/-- Twelve over the base horizon is at most `2x₀¹⁰⁰⁰`. -/
theorem base_inverse_time_le (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 1 ≤ X) :
    12/baseHorizon J X ≤ 2*X^1000 := by
  have hx0 : 0 < X := zero_lt_one.trans_le hX
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hj0 : (0 : ℝ) < J := zero_lt_one.trans_le hj
  have he : 12/baseHorizon J X=2*X^498/(J : ℝ)^2 := by
    unfold baseHorizon
    cas using hx0
  rw [he]
  calc
    _ ≤ 2*X^498 := div_le_self (by positivity) (one_le_pow₀ hj)
    _ ≤ 2*X^1000 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by decide)) (by norm_num)

/-- Twelve over the base horizon is at most twice the polynomial factor. -/
theorem inverse_time_le_factor (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 1 ≤ X) (n : ℕ) :
    12/baseHorizon J X ≤ 2*polynomialFactor J X n := by
  have hxn := le_scaleSequence J hJ X (zero_le_one.trans hX) n
  have hp := monomial_le_polynomialFactor J hJ X hX n 0 1000 (by decide) le_rfl
  simp only [pow_zero, one_mul] at hp
  exact (base_inverse_time_le J hJ X hX).trans
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (zero_le_one.trans hX) hxn 1000).trans hp)
      (by norm_num))

end Euler.PacketSourceParameterScales
