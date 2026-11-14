/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import Euler.Analysis.Gevrey.Basic
public import Euler.Mean.Boundary.Differentiation.Iterated

/-!
# Factorial bounds for the cutoff operator families

The derivative bounds displayed after (3.22), `‖curl(∂ᴶχ) N (∂ᴷχ) curl‖ ≤ C^{|J|+|K|+1}
((|J|+|K|)!)²`, are proved here in translated form. If the cutoff has support in a ball of
radius `R` and `‖Dⁿχ‖ ≤ C · majorant Rc 0 n`, then the `n`-th derivative of `a ↦ cutoffCurl (τ_a
χ)` is at most `cutoffGevreyAmplitude R Rc C · majorant (4 Rc) 0 n`, and likewise for the weak
potential.

## Main definitions

* `cutoffGevreyAmplitude`: the amplitude in the Gevrey bounds for the cutoff operators.

## Main results

* `cutoffOperation_gevrey`: Gevrey bounds for any linear cutoff operation bounded by `cutoffBound`.
* `cutoffCurl_gevrey`: the case of the cutoff curl.
* `weakPotential_gevrey`: the case of the weak potential.
* `mixedBoundaryOperator_gevrey`: Gevrey bounds for the mixed boundary operator.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section


namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerMeanSolenoidal Euler.MeanGradientTest EulerMeanCutoffCurl
  Euler.Gevrey Finset
open scoped ContDiff

/-- Enlarging the radius from `R` to `4R` enlarges the majorant. -/
private theorem majorant_four_radius (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    majorant R 0 n ≤ majorant (4*R) 0 n := by
  unfold majorant
  simp only [Nat.add_zero]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR (by linarith) n) (sq_nonneg _)

/-- One more derivative costs a factor `R` and a radius `4R`: `majorant R 0 (n + 1) ≤ R · majorant
(4R) 0 n`. -/
private theorem majorant_succ_le (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    majorant R 0 (n+1) ≤ R * majorant (4*R) 0 n := by
  have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self
  have hs : ((n : ℝ)+1)^2 ≤ (4 : ℝ)^n := by
    calc
      _ ≤ ((2 : ℝ)^n)^2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = _ := by rw [← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num
  have H := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (mul_nonneg hR (pow_nonneg hR n)) (sq_nonneg (n.factorial : ℝ)))
  unfold majorant
  simp only [Nat.add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ, mul_pow]
  nlinarith only [H]

/-- The amplitude `3 C_curl C (1 + Rc vol(B_R)^{1/3})` in the Gevrey bound for the cutoff
operators, where `R` is the support radius, `Rc` the derivative radius and `C` the cutoff size. -/
@[expose] def cutoffGevreyAmplitude (supportRadius coefficientRadius coefficientSize : ℝ) : ℝ :=
  3 * cutoffCurlConstant * coefficientSize *
    (1 + coefficientRadius *
      (volume (Metric.closedBall (0 : ℝ^3) supportRadius)).toReal ^ (1/3 : ℝ))

/-- The cutoff Gevrey amplitude is nonnegative. -/
private theorem cutoffGevreyAmplitude_nonneg (R Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) :
    0 ≤ cutoffGevreyAmplitude R Rc C := by
  unfold cutoffGevreyAmplitude
  have h := cutoffCurlConstant_pos.le
  positivity

section LinearCutoffOperation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear cutoff operation bounded by `cutoffBound` inherits Gevrey bounds from the cutoff:
`‖Dⁿ(a ↦ L(τ_a χ))‖ ≤ cutoffGevreyAmplitude R Rc C · majorant (4 Rc) 0 n`. -/
private theorem cutoffOperation_gevrey (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ)
    (hbound : ∀ χ, ‖L χ‖ ≤ cutoffBound χ)
    (χ : Cutoff) (R Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : ℝ^3) R)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n χ.field x‖ ≤ C * majorant Rc 0 n)
    (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ L (χ.translate b)) a‖ ≤
      cutoffGevreyAmplitude R Rc C * majorant (4*Rc) 0 n := by
  have H := cutoffOperation_iteratedFDeriv_bound L hadd hsmul hsub hbound n χ R
    (C * majorant Rc 0 n) (C * majorant Rc 0 (n+1)) hs (hb n) (hb (n+1)) a
  have hV : 0 ≤ (volume (Metric.closedBall (0 : ℝ^3) R)).toReal ^ (1/3 : ℝ) := by positivity
  have hinner := add_le_add
    (mul_le_mul_of_nonneg_left (majorant_four_radius Rc hRc n) hC)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (majorant_succ_le Rc hRc n) hC) hV)
  apply H.trans
  calc
    _ ≤ 3 * cutoffCurlConstant *
        (C * majorant (4*Rc) 0 n + C * (Rc * majorant (4*Rc) 0 n) *
          (volume (Metric.closedBall (0 : ℝ^3) R)).toReal ^ (1/3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hinner (mul_nonneg (by norm_num) cutoffCurlConstant_pos.le)
    _ = _ := by unfold cutoffGevreyAmplitude; ring

end LinearCutoffOperation

/-- Gevrey bounds for the translated cutoff curl family. -/
private theorem cutoffCurl_gevrey (χ : Cutoff) (R Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : ℝ^3) R)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n χ.field x‖ ≤ C * majorant Rc 0 n)
    (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ cutoffCurl (χ.translate b)) a‖ ≤
      cutoffGevreyAmplitude R Rc C * majorant (4*Rc) 0 n :=
  cutoffOperation_gevrey cutoffCurl cutoffCurl_add cutoffCurl_scale cutoffCurl_sub
    cutoffCurl_norm_le χ R Rc C hRc hC hs hb n a

/-- Gevrey bounds for the translated weak potential family. -/
private theorem weakPotential_gevrey (χ : Cutoff) (R Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : ℝ^3) R)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n χ.field x‖ ≤ C * majorant Rc 0 n)
    (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ weakPotential (χ.translate b)) a‖ ≤
      cutoffGevreyAmplitude R Rc C * majorant (4*Rc) 0 n :=
  cutoffOperation_gevrey weakPotential weakPotential_add weakPotential_scale weakPotential_sub
    weakPotential_operatorNorm_le χ R Rc C hRc hC hs hb n a

/-- Leibniz bound for the mixed boundary operator with translated cutoffs: its `n`-th derivative is
at most `∑ₖ (n choose k) ‖Dᵏ cutoffCurl‖ ‖Dⁿ⁻ᵏ weakPotential‖`. -/
private theorem mixedBoundaryOperator_iteratedFDeriv_le (χ ψ : Cutoff) (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n
      (fun b : ℝ^3 ↦ mixedBoundaryOperator (χ.translate b) (ψ.translate b)) a‖ ≤
      ∑ k ∈ range (n+1), (n.choose k : ℝ) *
        ‖iteratedFDeriv ℝ k (fun b : ℝ^3 ↦ cutoffCurl (χ.translate b)) a‖ *
        ‖iteratedFDeriv ℝ (n-k) (fun b : ℝ^3 ↦ weakPotential (ψ.translate b)) a‖ := by
  have h :=
    (ContinuousLinearMap.compL ℝ L2 homogeneousSpace
      L2).norm_iteratedFDeriv_le_of_bilinear_of_le_one
      (f := fun b : ℝ^3 ↦ cutoffCurl (χ.translate b))
      (g := fun b : ℝ^3 ↦ weakPotential (ψ.translate b))
      (cutoffCurl_contDiff χ) (weakPotential_contDiff ψ) a (n := n) (by simp)
      (by
        convert ContinuousLinearMap.norm_compL_le ℝ L2 homogeneousSpace L2 using 1)
  exact h

/-- Factorial bound `3 A_χ A_ψ · majorant (4 Rc) 0 n` for every derivative of the mixed boundary
operator with translated cutoffs, where `A_χ`, `A_ψ` are the cutoff Gevrey amplitudes. -/
theorem mixedBoundaryOperator_gevrey (χ ψ : Cutoff) (Rχ Rψ Rc Cχ Cψ : ℝ)
    (hRc : 0 ≤ Rc) (hCχ : 0 ≤ Cχ) (hCψ : 0 ≤ Cψ)
    (hsχ : tsupport χ.field ⊆ Metric.closedBall (0 : ℝ^3) Rχ)
    (hsψ : tsupport ψ.field ⊆ Metric.closedBall (0 : ℝ^3) Rψ)
    (hbχ : ∀ n x, ‖iteratedFDeriv ℝ n χ.field x‖ ≤ Cχ * majorant Rc 0 n)
    (hbψ : ∀ n x, ‖iteratedFDeriv ℝ n ψ.field x‖ ≤ Cψ * majorant Rc 0 n)
    (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n
      (fun b : ℝ^3 ↦ mixedBoundaryOperator (χ.translate b) (ψ.translate b)) a‖ ≤
      3 * cutoffGevreyAmplitude Rχ Rc Cχ * cutoffGevreyAmplitude Rψ Rc Cψ *
        majorant (4*Rc) 0 n := by
  have H := sequence_product_majorant (4*Rc)
    (cutoffGevreyAmplitude Rχ Rc Cχ) (cutoffGevreyAmplitude Rψ Rc Cψ)
    (mul_nonneg (by norm_num) hRc)
    (cutoffGevreyAmplitude_nonneg Rχ Rc Cχ hRc hCχ)
    (cutoffGevreyAmplitude_nonneg Rψ Rc Cψ hRc hCψ) 0 0
    (fun k ↦ ‖iteratedFDeriv ℝ k (fun b : ℝ^3 ↦ cutoffCurl (χ.translate b)) a‖)
    (fun k ↦ ‖iteratedFDeriv ℝ k (fun b : ℝ^3 ↦ weakPotential (ψ.translate b)) a‖)
    (fun k ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact cutoffCurl_gevrey χ Rχ Rc Cχ hRc hCχ hsχ hbχ k a)
    (fun k ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact weakPotential_gevrey ψ Rψ Rc Cψ hRc hCψ hsψ hbψ k a) n
  exact (mixedBoundaryOperator_iteratedFDeriv_le χ ψ n a).trans ((le_abs_self _).trans H)

end EulerMeanBoundary
