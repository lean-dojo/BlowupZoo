/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Optimizing the logarithmic gradient bound

The three-region estimate for `∇u` in §6.3 bounds a quantity `X` by `c (L + W log(1/ε) + ε^{1/4} H)`
for every scale `ε ∈ (0, 1)`, where `H` stands for `‖u‖_{H³}` and `W` for `‖ω‖∞`. The choice `ε = (e
+ H)^{-4}` balances the terms and gives `X ≤ c (1 + L + 4 W log(e + H))`, the logarithmic bound
(6.7).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace Euler.LogarithmicCutoff

open Real

/-- Choosing the heat scale only multiplies the logarithmic term by four. -/
theorem optimize_bound (X c L W H : ℝ) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hbound : ∀ ε : ℝ, 0 < ε → ε < 1 →
      X ≤ c * (L + W * (-log ε) + ε ^ (1 / 4 : ℝ) * H)) :
    X ≤ c * (1 + L + 4 * W * log (exp 1 + H)) := by
  let A := exp 1 + H
  have hE : 1 < exp (1 : ℝ) := by norm_num
  have hA1 : 1 < A := by dsimp [A]; linarith
  have hA0 : 0 < A := zero_lt_one.trans hA1
  have hl : 0 < log A := log_pos hA1
  let ε := exp (-4 * log A)
  have he0 : 0 < ε := exp_pos _
  have he1 : ε < 1 := by
    have hneg : -4 * log A < 0 := by linarith
    simpa only [ε, exp_zero] using exp_lt_exp.mpr hneg
  have heLog : -log ε = 4 * log A := by simp only [ε, log_exp]; ring
  have hePow : ε ^ (1 / 4 : ℝ) = A⁻¹ := by
    dsimp [ε]
    rw [rpow_def_of_pos (exp_pos _), log_exp,
      show (-4 * log A) * (1 / 4 : ℝ) = -log A by ring, exp_neg, exp_log hA0]
  have hHA : H ≤ A := le_add_of_nonneg_left (exp_pos 1).le
  have hsmall : A⁻¹ * H ≤ 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one hA0).mpr hHA
  have h := hbound ε he0 he1
  rw [heLog, hePow] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hc
  nlinarith only [hsmall]

end Euler.LogarithmicCutoff
