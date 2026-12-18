/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.Recurrence
import Euler.Construction.Scales.Stage.Geometry
import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Stage-indexed error sizes

The error terms of §5.5 of the Euler paper, written as explicit functions of the stage `n` after the
scales of (5.3) have been substituted. The functions are the horizon `Θ = C (1 + j² x_j²)`, which
majorizes `C (1 + x_j x_{j-1})` of §5.5, the parent shear bound `ε ≤ 2 exp (-x/(2 j^7))` from
(5.11), and the older gradient, prior and neighbor errors. `sourceCoefficientError` is their
combination in the coefficient bound. `polynomial_source_scale_summable` shows that the exponential
scale terms stay summable after multiplication by any fixed polynomial in `j` and `x_j`, hence by
any fixed power of `Θ`, and `shear_gradient_bound` gives such a majorant for the shear and
older-gradient product.

## Main definitions

* `Euler.PacketSourceScales.sourceTheta`: the horizon majorant.
* `Euler.PacketSourceScales.sourceEpsilon`: the bound for the inverse square root of the parent
  shear.
* `Euler.PacketSourceScales.sourceCoefficientError`: the combined coefficient error.

## Main results

* `Euler.PacketSourceScales.sourceTheta_bounds`: `1 ≤ Θ ≤ 2 C j² x_j²`.
* `Euler.PacketSourceScales.polynomial_source_scale_summable`: summability with a polynomial
  prefactor.
* `Euler.PacketSourceScales.shear_gradient_bound`: the exponential majorant of the shear
  and older-gradient product.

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

namespace Euler.PacketSourceScales

open Real Euler.Scale Euler.PacketScaleGeometry

/-- A fixed polynomial majorant for the dimensionless stage horizon. -/
@[expose] noncomputable def sourceTheta (J : ℕ) (C : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  C * (1 + ((J + n : ℕ) : ℝ) ^ 2 * (x n) ^ 2)

/-- The upper bound for the square-root inverse parent shear from (5.11). -/
@[expose] noncomputable def sourceEpsilon (J : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * exp (-x n / (2 * ((J - 1 + n : ℕ) : ℝ) ^ 7))

/-- The older gradient bound expressed using the quadratic recurrence. -/
@[expose] noncomputable def sourceOlderGradient (J : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 + exp (x n / (((J - 1 + n : ℕ) : ℝ) ^ 2 * ((J - 2 + n : ℕ) : ℝ) ^ 7))

/-- The inverse fourth root of the preceding packet frequency. -/
@[expose] noncomputable def sourcePriorError (J : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  exp (-x n / (4 * ((J - 1 + n : ℕ) : ℝ) ^ 4))

/-- The neighbor error with the support, frequency, and shear scales of (5.3). -/
@[expose] noncomputable def sourceNeighborError (J : ℕ) (c : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  exp (-x n / ((J + n : ℕ) : ℝ) ^ (7 / 2 : ℝ) +
    c * x n / ((J - 1 + n : ℕ) : ℝ) ^ 4 +
    c * x n / ((J - 1 + n : ℕ) : ℝ) ^ 7)

/-- The full coefficient error entering the normalized ray and velocity equations. -/
@[expose] noncomputable def sourceCoefficientError (J : ℕ) (C c : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  16 * (sourceEpsilon J x n * sourceTheta J C x n * sourceOlderGradient J x n ^ 2 +
    sourcePriorError J x n + sourceNeighborError J c x n)

/-- The horizon majorant is bounded by a single monomial. -/
theorem sourceTheta_bounds {J : ℕ} (hJ : 1 ≤ J) {C : ℝ} (hC : 1 ≤ C)
    {x : ℕ → ℝ} (hx : ∀ n, 1 ≤ x n) (n : ℕ) :
    1 ≤ sourceTheta J C x n ∧
      sourceTheta J C x n ≤ 2 * C * ((J + n : ℕ) : ℝ) ^ 2 * (x n) ^ 2 := by
  have hj : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
  have hjx : 1 ≤ ((J + n : ℕ) : ℝ) ^ 2 * (x n) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj) (one_le_pow₀ (hx n))
  unfold sourceTheta
  have hC₀ : 0 ≤ C := by linarith
  constructor
  · nlinarith only [hC, hjx, mul_nonneg hC₀ (by nlinarith only [hjx] :
      0 ≤ ((J + n : ℕ) : ℝ) ^ 2 * (x n) ^ 2)]
  · have hh := mul_le_mul_of_nonneg_left hjx hC₀
    nlinarith only [hh]

/-- The explicit logarithmic scale comparison also allows an arbitrary
fixed polynomial prefactor. -/
theorem polynomial_source_scale_summable
    (J d B : ℕ) (hJ : d < J) (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A b c C : ℝ) (p q : ℕ) (hAB : A < B) (hb : 0 < b) (hC : 0 < C) :
    Summable (fun n ↦ C * ((J + n : ℕ) : ℝ) ^ p * (x n) ^ q *
      exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A) +
        c * (x n / ((J - d + n : ℕ) : ℝ) ^ B))) := by
  have hh := source_scale_exponential_summable J d B hJ x hx0 hx A b c (log C) p q hAB hb
  have hxp := quadratic_growth_pos J (by omega) x hx0 hx
  apply hh.congr
  intro n
  have hj : (0 : ℝ) < (J + n : ℕ) := by exact_mod_cast (show 0 < J + n by omega)
  simp only [exp_add, exp_log hC, exp_natCast_mul, exp_log hj, exp_log (hxp n)]
  ring

/-- The shear and older-gradient product has an explicit decaying
exponential majorant at every normal stage after the two base exceptions. -/
theorem shear_gradient_bound
    (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (n : ℕ) :
    sourceEpsilon J x n * sourceOlderGradient J x n ^ 2 ≤
      8 * exp (-(1 / 2) * (x n / ((J + n : ℕ) : ℝ) ^ 7) +
        2 * (x n / ((J - 2 + n : ℕ) : ℝ) ^ 9)) := by
  have ho : (1 : ℝ) ≤ (J - 2 + n : ℕ) := by exact_mod_cast (show 1 ≤ J - 2 + n by omega)
  have hop : ((J - 2 + n : ℕ) : ℝ) ≤ ((J - 1 + n : ℕ) : ℝ) := by
    exact_mod_cast (show J - 2 + n ≤ J - 1 + n by omega)
  have hp : (0 : ℝ) < (J - 1 + n : ℕ) :=
    lt_of_lt_of_le (by linarith : (0 : ℝ) < (J - 2 + n : ℕ)) hop
  have hpj : ((J - 1 + n : ℕ) : ℝ) ≤ ((J + n : ℕ) : ℝ) := by norm_num
  have hpow := pow_le_pow_left₀ hp.le hpj 7
  have hd := div_le_div_of_nonneg_left (hx n)
    (by positivity : 0 < 2 * ((J - 1 + n : ℕ) : ℝ) ^ 7)
    (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2))
  have he : sourceEpsilon J x n ≤ 2 * exp (-(1 / 2) * (x n / ((J + n : ℕ) : ℝ) ^ 7)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply exp_le_exp.mpr
    convert! neg_le_neg hd using 1 <;> ring
  have hden : ((J - 2 + n : ℕ) : ℝ) ^ 9 ≤
      ((J - 1 + n : ℕ) : ℝ) ^ 2 * ((J - 2 + n : ℕ) : ℝ) ^ 7 := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_trans zero_le_one ho) hop 2)
      (by positivity : 0 ≤ ((J - 2 + n : ℕ) : ℝ) ^ 7)
    simpa only [← pow_add] using hh
  have hdG := div_le_div_of_nonneg_left (hx n)
    (by positivity : 0 < ((J - 2 + n : ℕ) : ℝ) ^ 9) hden
  have hg : sourceOlderGradient J x n ≤ 2 * exp (x n / ((J - 2 + n : ℕ) : ℝ) ^ 9) := by
    have hle := exp_le_exp.mpr hdG
    have h1 : 1 ≤ exp (x n / ((J - 2 + n : ℕ) : ℝ) ^ 9) :=
      one_le_exp_iff.mpr (div_nonneg (hx n) (by positivity))
    unfold sourceOlderGradient
    linarith
  have hg₀ : 0 ≤ sourceOlderGradient J x n := by unfold sourceOlderGradient; positivity
  have hh := mul_le_mul he (pow_le_pow_left₀ hg₀ hg 2) (sq_nonneg _) (by positivity)
  convert! hh using 1
  rw [exp_add, show (2 : ℝ) * (x n / ((J - 2 + n : ℕ) : ℝ) ^ 9) =
    x n / ((J - 2 + n : ℕ) : ℝ) ^ 9 + x n / ((J - 2 + n : ℕ) : ℝ) ^ 9 by ring, exp_add]
  ring

end Euler.PacketSourceScales

end

end
