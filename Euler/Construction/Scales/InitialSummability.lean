/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.Source.Parameters
public import Euler.Construction.Scales.Uniform.FrequencyScales
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Summability of the initial majorants

On the stage scale sequence the logarithms of the two initial bounds are (6.1) and (6.2): the
oscillatory bound gains `−bx_{j−1}` against `mx_{j−1}/j²`, and the mean bound gains `−2x_{j−1}/j²`
against `mx_{j−1}/j^{7/2}`. `high_expansion` and `mean_expansion` write the majorants in this
exponential form. `high_summable` and `mean_summable` prove that both series converge, the mean
keeping its full factor `k⁻²`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 18.
-/

public section

noncomputable section

namespace Euler.PacketInitialScale

open Real Euler.PacketSourceScales Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence
  Euler.PacketUniformFrequencyScales Euler.PacketSourceParameterScales

/-- The majorant of the oscillatory initial increment at stage `n`, as in (6.1). -/
@[expose] def highMajorant (J : ℕ) (C c K : ℝ) (p q N m : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  (supportScale J X n)⁻¹^m*(frequency J X n)^m*
    (K*(parameterEnvelope J C c p q X n)^N)*exp (-scaleSequence J X n/8)

/-- The majorant of the mean initial increment at stage `n`, as in (6.2). -/
@[expose] def meanMajorant (J : ℕ) (C c K : ℝ) (p q N m : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  (supportScale J X n)⁻¹^m/(frequency J X n)^2*
    (K*(parameterEnvelope J C c p q X n)^N)

/-- The oscillatory majorant written as a polynomial factor times an exponential. -/
private theorem high_expansion (J : ℕ) (C c K : ℝ) (p q N m : ℕ) (X : ℝ) (n : ℕ) :
    highMajorant J C c K p q N m X n=
      (K*C^N)*((J+n : ℕ) : ℝ)^(p*N)*(scaleSequence J X n)^(q*N)*
        exp (-(scaleSequence J X n/8)+
          (m : ℝ)*(scaleSequence J X n/((J+n : ℕ) : ℝ)^2)+
          (m : ℝ)*(scaleSequence J X n/((J+n : ℕ) : ℝ)^(7/2 : ℝ))+
          (N : ℝ)*(c*(scaleSequence J X n/((J-1+n : ℕ) : ℝ)^3))) := by
  simp only [highMajorant, parameterEnvelope, supportScale, frequency, mul_pow,
    ← pow_mul, exp_add, exp_natCast_mul, neg_div, exp_neg, inv_inv]
  ring

/-- The mean majorant written as a polynomial factor times an exponential. -/
private theorem mean_expansion (J : ℕ) (C c K : ℝ) (p q N m : ℕ) (X : ℝ) (n : ℕ) :
    meanMajorant J C c K p q N m X n=
      (K*C^N)*((J+n : ℕ) : ℝ)^(p*N)*(scaleSequence J X n)^(q*N)*
        exp (-2*(scaleSequence J X n/((J+n : ℕ) : ℝ)^2)+
          (m : ℝ)*(scaleSequence J X n/((J+n : ℕ) : ℝ)^(7/2 : ℝ))+
          (N : ℝ)*(c*(scaleSequence J X n/((J-1+n : ℕ) : ℝ)^3))) := by
  have he (x : ℝ) : exp (-2*x)=((exp x)^2)⁻¹ := by cas
  simp only [meanMajorant, parameterEnvelope, supportScale, frequency, mul_pow,
    ← pow_mul, exp_add, exp_natCast_mul, neg_div, exp_neg, inv_inv, he]
  ring

/-- Dividing the scale by `(J+n)^a` gives at most dividing it by `(J−1+n)^p`, when `p ≤ a`. -/
theorem scaleSequence_div_rpow_le_div_pow (J : ℕ) (hJ : 2 ≤ J)
    (X : ℝ) (hX : 1 ≤ X) (n p : ℕ) (a : ℝ) (hpa : (p : ℝ) ≤ a) :
    scaleSequence J X n/((J+n : ℕ) : ℝ)^a ≤
      scaleSequence J X n/((J-1+n : ℕ) : ℝ)^p := by
  have hj : (1 : ℝ) ≤ (J+n : ℕ) := by exact_mod_cast (show 1 ≤ J+n by omega)
  have hp : (1 : ℝ) ≤ (J-1+n : ℕ) := by exact_mod_cast (show 1 ≤ J-1+n by omega)
  have hjp : ((J-1+n : ℕ) : ℝ) ≤ (J+n : ℕ) := by exact_mod_cast (show J-1+n ≤ J+n by omega)
  have hb : ((J-1+n : ℕ) : ℝ)^p ≤ ((J+n : ℕ) : ℝ)^a :=
    (pow_le_pow_left₀ (zero_le_one.trans hp) hjp p).trans
      (by simpa only [rpow_natCast] using rpow_le_rpow_of_exponent_le hj hpa)
  exact div_le_div_of_nonneg_left (zero_le_one.trans (sequence_one_le J (by omega) X hX n))
    (by positivity) hb

/-- The oscillatory majorants are summable over the stages. -/
theorem high_summable (J : ℕ) (hJ : 2 ≤ J) (C c K : ℝ)
    (hC : 0 < C) (hc : 0 ≤ c) (hK : 0 < K)
    (p q N m : ℕ) (X : ℝ) (hX : 1 ≤ X) :
    Summable (highMajorant J C c K p q N m X) := by
  have hs := polynomial_source_scale_summable J 1 2 (by omega)
    (scaleSequence J X) (zero_lt_one.trans_le hX) (scaleSequence_succ J X)
    0 (1/8) (2*(m : ℝ)+(N : ℝ)*c) (K*C^N) (p*N) (q*N)
    (by norm_num) (by norm_num) (by positivity)
  apply hs.of_nonneg_of_le
  · intro n
    unfold highMajorant parameterEnvelope supportScale frequency
    have hx := zero_le_one.trans (sequence_one_le J (by omega) X hX n)
    positivity
  · intro n
    rw [high_expansion]
    have hx := zero_le_one.trans (sequence_one_le J (by omega) X hX n)
    have hp : (1 : ℝ) ≤ (J-1+n : ℕ) := by exact_mod_cast (show 1 ≤ J-1+n by omega)
    have h1 := scaleSequence_div_rpow_le_div_pow J hJ X hX n 2 2 (by norm_num)
    norm_num only [rpow_ofNat] at h1
    have h2 := scaleSequence_div_rpow_le_div_pow J hJ X hX n 2 (7/2) (by norm_num)
    have h3 : scaleSequence J X n/((J-1+n : ℕ) : ℝ)^3 ≤
        scaleSequence J X n/((J-1+n : ℕ) : ℝ)^2 :=
      div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_right₀ hp (by decide))
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply exp_le_exp.mpr
    simp only [rpow_zero, div_one]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left h3 (mul_nonneg (Nat.cast_nonneg N) hc)]

/-- The mean majorants are summable over the stages. -/
theorem mean_summable (J : ℕ) (hJ : 2 ≤ J) (C c K : ℝ)
    (hC : 0 < C) (hK : 0 < K)
    (p q N m : ℕ) (X : ℝ) (hX : 1 ≤ X) :
    Summable (meanMajorant J C c K p q N m X) := by
  have hs := polynomial_source_scale_summable J 1 3 (by omega)
    (scaleSequence J X) (zero_lt_one.trans_le hX) (scaleSequence_succ J X)
    2 2 ((m : ℝ)+(N : ℝ)*c) (K*C^N) (p*N) (q*N)
    (by norm_num) (by norm_num) (by positivity)
  apply hs.of_nonneg_of_le
  · intro n
    unfold meanMajorant parameterEnvelope supportScale frequency
    have hx := zero_le_one.trans (sequence_one_le J (by omega) X hX n)
    positivity
  · intro n
    rw [mean_expansion]
    have hx := zero_le_one.trans (sequence_one_le J (by omega) X hX n)
    have h1 := scaleSequence_div_rpow_le_div_pow J hJ X hX n 3 (7/2) (by norm_num)
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply exp_le_exp.mpr
    norm_num only [rpow_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)]

end Euler.PacketInitialScale
