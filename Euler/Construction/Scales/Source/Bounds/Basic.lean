/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Scales.Stage.Scales
public import Euler.Construction.Scales.Stage.Time
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Monomial cost bounds for the scale expressions

The scale checks of §5.5 compare every stage error with a monomial
`C jᵖ x^q exp(-b x/jᵃ + c x/(j-d)ᴮ)` in the stage index `j` and the scale `x = x_{j-1}`. This
file defines that monomial cost. It bounds each scale expression of (5.3) to (5.11) by one: the
prior, neighbour and coefficient errors, the extra time, the time ratio, the parent square ratio
and the good cost. A `Θ`-weighted monomial is again a monomial, so the estimates yield a finite
list of exponential costs for the uniform scale choice. No field data enters.

## Main definitions

* `monomialCost`: the monomial cost `C jᵖ x^q exp(-b x/jᵃ + c x/(j-d)ᴮ)`.

## Main results

* `theta_weighted_monomial_bound`: a `Θ`-weighted monomial cost is a monomial cost.
* `sourceCoefficientError_bound`: the coefficient error is controlled by three monomial costs.
* `sourceExtraTime_bound`, `sourceTimeRatio_bound`, `sourceParentSquareRatio_eq`,
  `sourceGoodCost_bound`: the remaining scale expressions as monomial costs.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.PacketSourceScaleBounds

open Real Euler.PacketSourceScales Euler.PacketSourceTime

/-- The monomial cost `C jᵖ x^q exp(-b x/jᵃ + c x/(j-d)ᴮ)` at stage `j = J + n`, with `x = x n`. -/
@[expose] def monomialCost (J d B : ℕ) (a b c C : ℝ) (p q : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  C * ((J + n : ℕ) : ℝ)^p * (x n)^q *
    exp (-b * (x n / ((J + n : ℕ) : ℝ)^a) +
      c * (x n / ((J - d + n : ℕ) : ℝ)^B))

/-- A monomial cost with nonnegative coefficient is nonnegative. -/
theorem monomialCost_nonneg (J d B : ℕ) (a b c C : ℝ) (p q : ℕ)
    (x : ℕ → ℝ) (n : ℕ) (hC : 0 ≤ C) (hx : 0 ≤ x n) :
    0 ≤ monomialCost J d B a b c C p q x n := by cas

/-- A monomial cost with positive coefficient is the exponential of its logarithm. -/
theorem monomialCost_eq_exp (J d B : ℕ) (a b c C : ℝ) (p q : ℕ)
    (x : ℕ → ℝ) (n : ℕ) (hJ : 1 ≤ J) (hC : 0 < C) (hx : 0 < x n) :
    monomialCost J d B a b c C p q x n =
      exp (-b * (x n / ((J + n : ℕ) : ℝ)^a) +
        c * (x n / ((J - d + n : ℕ) : ℝ)^B) +
        log C + p * log ((J + n : ℕ) : ℝ) + q * log (x n)) := by
  have hj : (0 : ℝ) < (J + n : ℕ) := by exact_mod_cast (show 0 < J+n by omega)
  simp only [monomialCost, exp_add, exp_log hC, exp_natCast_mul, exp_log hj, exp_log hx]
  ring

/-- Multiplying a monomial cost by `Θᴬ` gives a monomial cost with coefficient `D(2C)ᴬ` and both
powers raised by `2A`. -/
private theorem theta_weighted_monomial_bound
    (J d B : ℕ) (a b c D C : ℝ) (p q A : ℕ) (x : ℕ → ℝ) (n : ℕ)
    (hJ : 1 ≤ J) (hC : 1 ≤ C) (hD : 0 ≤ D) (hx : ∀ n, 1 ≤ x n) :
    monomialCost J d B a b c D p q x n * sourceTheta J C x n^A ≤
      monomialCost J d B a b c (D*(2*C)^A) (p+2*A) (q+2*A) x n := by
  have hθ := pow_le_pow_left₀ (le_trans zero_le_one (sourceTheta_bounds hJ hC hx n).1)
    (sourceTheta_bounds hJ hC hx n).2 A
  have hh := mul_le_mul_of_nonneg_left hθ
    (monomialCost_nonneg J d B a b c D p q x n hD (le_trans zero_le_one (hx n)))
  convert! hh using 1
  simp only [monomialCost, mul_pow, pow_add, ← pow_mul]
  ring

/-- The prior error is at most `exp(-x/(4j⁴))`. -/
private theorem sourcePriorError_bound (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (n : ℕ)
    (hx : 0 ≤ x n) :
    sourcePriorError J x n ≤ exp (-(1/4)*(x n/((J+n : ℕ) : ℝ)^4)) := by
  have hp : (0 : ℝ) < (J-1+n : ℕ) := by exact_mod_cast (show 0 < J-1+n by omega)
  have hpj : ((J-1+n : ℕ) : ℝ) ≤ (J+n : ℕ) := by exact_mod_cast (show J-1+n ≤ J+n by omega)
  have hd := div_le_div_of_nonneg_left hx
    (show 0 < 4*((J-1+n : ℕ) : ℝ)^4 by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hpj 4) (by norm_num : (0:ℝ) ≤ 4))
  apply exp_le_exp.mpr
  change -x n/(4*((J-1+n : ℕ) : ℝ)^4) ≤ _
  convert! neg_le_neg hd using 1 <;> ring

/-- The neighbour error is at most `exp(-x/j^{7/2} + 2c x/(j-1)⁴)`. -/
private theorem sourceNeighborError_bound (J : ℕ) (hJ : 3 ≤ J) (c : ℝ) (hc : 0 ≤ c)
    (x : ℕ → ℝ) (n : ℕ) (hx : 0 ≤ x n) :
    sourceNeighborError J c x n ≤
      exp (-(x n/((J+n : ℕ) : ℝ)^(7/2 : ℝ)) +
        (2*c)*(x n/((J-1+n : ℕ) : ℝ)^4)) := by
  have hp : (1 : ℝ) ≤ (J-1+n : ℕ) := by exact_mod_cast (show 1 ≤ J-1+n by omega)
  have hd := div_le_div_of_nonneg_left (mul_nonneg hc hx)
    (by positivity : 0 < ((J-1+n : ℕ) : ℝ)^4)
    (pow_le_pow_right₀ hp (by decide : 4 ≤ 7))
  unfold sourceNeighborError
  apply exp_le_exp.mpr
  simp only [div_eq_mul_inv] at hd ⊢
  nlinarith only [hd]

/-- The complete coefficient error is controlled by three explicit costs,
with exactly the preceding-stage powers and the support exponent 7/2. -/
theorem sourceCoefficientError_bound (J : ℕ) (hJ : 3 ≤ J) (C c : ℝ)
    (hC : 1 ≤ C) (hc : 0 ≤ c) (A : ℕ) (x : ℕ → ℝ) (hx : ∀ n, 1 ≤ x n) (n : ℕ) :
    sourceCoefficientError J C c x n * sourceTheta J C x n^A ≤
      monomialCost J 2 9 7 (1/2) 2 (128*(2*C)^(A+1)) (2*(A+1)) (2*(A+1)) x n +
      monomialCost J 0 5 4 (1/4) 0 (16*(2*C)^A) (2*A) (2*A) x n +
      monomialCost J 1 4 (7/2) 1 (2*c) (16*(2*C)^A) (2*A) (2*A) x n := by
  have hJ1 : 1 ≤ J := by omega
  have hθ : 0 ≤ sourceTheta J C x n := le_trans zero_le_one (sourceTheta_bounds hJ1 hC hx n).1
  have hxp : ∀ n, 0 ≤ x n := fun n ↦ le_trans zero_le_one (hx n)
  have hs := mul_le_mul_of_nonneg_right
    (shear_gradient_bound J hJ x hxp n) (pow_nonneg hθ (A+1))
  have hs16 := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 16)
  have hsm := theta_weighted_monomial_bound J 2 9 7 (1/2) 2 128 C 0 0 (A+1) x n hJ1 hC
    (by norm_num) hx
  have hshear : 16*(sourceEpsilon J x n*sourceTheta J C x n*sourceOlderGradient J x n^2)*
      sourceTheta J C x n^A ≤
      monomialCost J 2 9 7 (1/2) 2 (128*(2*C)^(A+1)) (2*(A+1)) (2*(A+1)) x n := by
    apply le_trans _ (by simpa only [Nat.zero_add] using hsm)
    convert! hs16 using 1 <;> simp only [monomialCost, rpow_ofNat, pow_zero, mul_one, pow_succ] <;>
        ring
  have hp := mul_le_mul_of_nonneg_right
    (sourcePriorError_bound J hJ x n (hxp n)) (pow_nonneg hθ A)
  have hp16 := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 16)
  have hpm := theta_weighted_monomial_bound J 0 5 4 (1/4) 0 16 C 0 0 A x n hJ1 hC
    (by norm_num) hx
  have hprior : 16*sourcePriorError J x n*sourceTheta J C x n^A ≤
      monomialCost J 0 5 4 (1/4) 0 (16*(2*C)^A) (2*A) (2*A) x n := by
    apply le_trans _ (by simpa only [Nat.zero_add] using hpm)
    simpa only [monomialCost, rpow_ofNat, zero_mul, add_zero, pow_zero, mul_one,
        mul_assoc] using hp16
  have hn := mul_le_mul_of_nonneg_right
    (sourceNeighborError_bound J hJ c hc x n (hxp n)) (pow_nonneg hθ A)
  have hn16 := mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 16)
  have hnm := theta_weighted_monomial_bound J 1 4 (7/2) 1 (2*c) 16 C 0 0 A x n hJ1 hC
    (by norm_num) hx
  have hneighbor : 16*sourceNeighborError J c x n*sourceTheta J C x n^A ≤
      monomialCost J 1 4 (7/2) 1 (2*c) (16*(2*C)^A) (2*A) (2*A) x n := by
    apply le_trans _ (by simpa only [Nat.zero_add] using hnm)
    simpa only [monomialCost, neg_one_mul, pow_zero, mul_one, mul_assoc] using hn16
  have hh := add_le_add (add_le_add hshear hprior) hneighbor
  convert! hh using 1
  unfold sourceCoefficientError
  ring

/-- The `Θᴬ`-weighted extra time is a monomial cost. -/
theorem sourceExtraTime_bound (J : ℕ) (hJ : 1 ≤ J) (C : ℝ) (hC : 1 ≤ C)
    (A : ℕ) (x : ℕ → ℝ) (hx : ∀ n, 1 ≤ x n) (n : ℕ)
    (a : ℝ) (ha : 0 ≤ a) (ha₂ : a ≤ 2) :
    2*sqrt (a*exp (x n/((J-1+n : ℕ) : ℝ)^7))*sourceNextTimeWidth J x n*
      sourceTheta J C x n^A ≤
      monomialCost J 1 7 5 (1/2) (1/2) (48*(2*C)^A) (6+2*A) (2+2*A) x n := by
  have hθ : 0 ≤ sourceTheta J C x n := le_trans zero_le_one (sourceTheta_bounds hJ hC hx n).1
  have hh := mul_le_mul_of_nonneg_right (extra_time_bound J hJ x n ha ha₂) (pow_nonneg hθ A)
  have hm := theta_weighted_monomial_bound J 1 7 5 (1/2) (1/2) 48 C 6 2 A x n hJ hC (by norm_num) hx
  apply le_trans hh
  simpa only [monomialCost, rpow_ofNat] using hm

/-- The time ratio is at most a monomial cost with coefficient `4` and power `j⁴`. -/
theorem sourceTimeRatio_bound (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ) (n : ℕ) :
    sourceTimeRatio J x n ≤ monomialCost J 1 7 5 (1/2) (1/2) 4 4 0 x n := by
  have hj : (1 : ℝ) ≤ (J+n : ℕ) := by exact_mod_cast (show 1 ≤ J+n by omega)
  have hp : (((J+n : ℕ) : ℝ)+1)^2 ≤ 4*((J+n : ℕ) : ℝ)^2 := by nlinarith only [hj]
  have hh := mul_le_mul_of_nonneg_right hp (sq_nonneg ((J+n : ℕ) : ℝ))
  have he := mul_le_mul_of_nonneg_right hh
    (exp_pos (-x n/(2*((J+n : ℕ) : ℝ)^5)+x n/(2*((J-1+n : ℕ) : ℝ)^7))).le
  have hexp : exp (-x n/(2*((J+n : ℕ) : ℝ)^5)+x n/(2*((J-1+n : ℕ) : ℝ)^7)) =
      exp (-(1/2)*(x n/((J+n : ℕ) : ℝ)^5)+(1/2)*(x n/((J-1+n : ℕ) : ℝ)^7)) := by
    congr 1
    ring
  rw [hexp] at he
  convert! he using 1 <;> simp only [sourceTimeRatio, monomialCost, rpow_ofNat, pow_zero, mul_one]
  · rw [hexp]
  · ring

/-- The parent square ratio `h_{j-1}²/h_j` is a monomial cost. -/
theorem sourceParentSquareRatio_eq (J : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    exp (2*x n/((J-1+n : ℕ) : ℝ)^7)/exp (x n/((J+n : ℕ) : ℝ)^5) =
      monomialCost J 1 7 5 1 2 1 0 0 x n := by
  rw [← exp_sub]
  simp only [monomialCost, pow_zero, mul_one, one_mul, neg_one_mul, rpow_ofNat]
  congr 1
  ring

/-- The good cost `δ_j h_j h_{j-1}` is at most a monomial cost. -/
theorem sourceGoodCost_bound (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (n : ℕ) (hx : 0 ≤ x n) :
    exp (-x n/((J+n : ℕ) : ℝ)^3)*exp (x n/((J+n : ℕ) : ℝ)^5)*
      exp (x n/((J-1+n : ℕ) : ℝ)^7) ≤ monomialCost J 1 5 3 1 2 1 0 0 x n := by
  have hp : (1 : ℝ) ≤ (J-1+n : ℕ) := by exact_mod_cast (show 1 ≤ J-1+n by omega)
  have hpj : ((J-1+n : ℕ) : ℝ) ≤ (J+n : ℕ) := by exact_mod_cast (show J-1+n ≤ J+n by omega)
  have hd₁ := div_le_div_of_nonneg_left hx (by positivity : 0 < ((J-1+n : ℕ) : ℝ)^5)
    (pow_le_pow_left₀ (le_trans zero_le_one hp) hpj 5)
  have hd₂ := div_le_div_of_nonneg_left hx (by positivity : 0 < ((J-1+n : ℕ) : ℝ)^5)
    (pow_le_pow_right₀ hp (by decide : 5 ≤ 7))
  rw [← exp_add, ← exp_add]
  simp only [monomialCost, pow_zero, mul_one, one_mul, neg_one_mul, rpow_ofNat]
  apply exp_le_exp.mpr
  simp only [div_eq_mul_inv] at hd₁ hd₂ ⊢
  nlinarith only [hd₁, hd₂]

end Euler.PacketSourceScaleBounds
