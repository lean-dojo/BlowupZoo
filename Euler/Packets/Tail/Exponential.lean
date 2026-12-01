/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import PDE.Analysis.Scalar.ElementaryBounds
import Mathlib.Tactic.NormNum.RealSqrt
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Exponential tail from the polynomial grade base

The source's exponential tail follows quantitatively from the polynomial
grade base. Under the frequency guard the grade ratio `B/k` is at most
`k^(-99/100)`, and a truncation `N ≥ X - 1` makes the normalized tail at
most `k^(-7X/10)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketTailBound

open Real

/-- The frequency guard `B ≤ k^(1/100)` gives `B/k ≤ k^(-99/100)`. -/
private theorem grade_ratio_le_decay (k B : ℝ) (hk : 0 < k) (hB : B ≤ k ^ (1 / 100 : ℝ)) :
    B/k ≤ k^(-99/100 : ℝ) := by
  calc
    B/k ≤ k^(1/100 : ℝ)/k := div_le_div_of_nonneg_right hB hk.le
    _ = k^(-99/100 : ℝ) := by cas

/-- The frequency guard with `k ≥ 4` gives `B/k ≤ 1/2`. -/
theorem grade_ratio_le_half (k B : ℝ) (hk : 4 ≤ k) (hB : B ≤ k ^ (1 / 100 : ℝ)) :
    B/k ≤ 1/2 := by
  have hk0 : 0 < k := by linarith
  have hsqrt : (2 : ℝ) ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by linarith)
  calc
    B/k ≤ k^(-99/100 : ℝ) := grade_ratio_le_decay k B hk0 hB
    _ ≤ k^(-(1/2) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = (Real.sqrt k)⁻¹ := by rw [Real.rpow_neg hk0.le, ← Real.sqrt_eq_rpow]
    _ ≤ 1/2 := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<2) hsqrt

/-- For `k ≥ 4`, `X ≥ 6` and `B`, `C` at most `k^(1/100)`, once the truncation `N` is at least
`X - 1` the normalized tail `2CkB(B/k)^(N+1)` is at most `k^(-7X/10)`. -/
theorem normalized_tail_exponential (k B C X : ℝ) (hk : 4 ≤ k) (hB0 : 0 ≤ B)
    (hC0 : 0 ≤ C) (hB : B ≤ k ^ (1 / 100 : ℝ)) (hC : C ≤ k ^ (1 / 100 : ℝ))
    (N : ℕ) (hX : 6 ≤ X) (hN : X - 1 ≤ (N : ℝ)) :
    2*C*k*B*(B/k)^(N+1) ≤ Real.exp (-(7/10)*X*Real.log k) := by
  have hk0 : 0 < k := by linarith
  have htwo : (2 : ℝ) ≤ k^(1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hCB : C*k*B ≤ k^(102/100 : ℝ) := by
    calc
      C*k*B ≤ k^(1/100 : ℝ)*k*k^(1/100 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hC hk0.le) hB hB0 (by positivity)
      _ = k^(1/100 : ℝ)*k^(1 : ℝ)*k^(1/100 : ℝ) := by rw [Real.rpow_one]
      _ = k^(102/100 : ℝ) := by
        rw [← Real.rpow_add hk0, ← Real.rpow_add hk0]
        norm_num
  have hp := pow_le_pow_left₀ (div_nonneg hB0 hk0.le)
    (grade_ratio_le_decay k B hk0 hB) (N+1)
  calc
    2*C*k*B*(B/k)^(N+1) = (2*(C*k*B))*(B/k)^(N+1) := by ring
    _ ≤ (k^(1/2 : ℝ)*k^(102/100 : ℝ))*(k^(-99/100 : ℝ))^(N+1) :=
      mul_le_mul (mul_le_mul htwo hCB (by positivity) (by positivity)) hp
        (by positivity) (by positivity)
    _ = k^((53/100)-(99/100)*(N : ℝ)) := by
      rw [← Real.rpow_mul_natCast hk0.le, ← Real.rpow_add hk0, ← Real.rpow_add hk0]
      congr 1
      push_cast
      ring
    _ ≤ k^(-(7/10)*X) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = Real.exp (-(7/10)*X*Real.log k) := by
      rw [Real.rpow_def_of_pos hk0]
      congr 1
      ring

end Euler.PacketTailBound
