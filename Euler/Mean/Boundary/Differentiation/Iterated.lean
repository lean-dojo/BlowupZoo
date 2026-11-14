/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Boundary.Differentiation.Frechet
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# All-order derivatives of the cutoff operator families

Iterating `Euler.Mean.Boundary.Differentiation.Frechet`, the `n`-th derivative of `a ↦ L(τ_a χ)` for
a linear cutoff operation `L` is `L` applied to an `n`-fold directional derivative of `χ`. Combined
with `‖L ψ‖ ≤ cutoffBound ψ`, this bounds every derivative of the cutoff curl and weak potential
families by derivatives of `χ`, with a support-volume factor that does not depend on `n`.

## Main results

* `cutoffOperation_iteratedFDeriv_succ`: one derivative of `b ↦ L (τ_b χ)` moves onto the cutoff as
  a directional derivative.
* `cutoffOperation_iteratedFDeriv_bound`: bounds on the `n`-th and `(n + 1)`-th derivatives of `χ`
  bound the `n`-th derivative of `b ↦ L (τ_b χ)`.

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

open MeasureTheory InnerProductSpace EulerMeanCutoffCurl
open scoped ContDiff

/-- The `n`-th derivative of the directional derivative `∂_v χ` is bounded by `‖v‖` times the `(n +
1)`-th derivative of `χ`. -/
private theorem Cutoff.norm_iteratedFDeriv_directional (χ : Cutoff) (v x : ℝ^3) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (χ.directional v).field x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n+1) χ.field x‖ := by
  have H := norm_iteratedFDeriv_clm_apply_const
    (f := fderiv ℝ χ.field) (c := v) (n := n) (x := x)
    (χ.smooth.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)
  simpa only [Cutoff.directional, norm_iteratedFDeriv_fderiv] using H

section LinearCutoffOperation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `(n + 1)`-th derivative of `b ↦ L (τ_b χ)` in the directions `m` is the `n`-th derivative of
`b ↦ L (τ_b ∂_{m_n} χ)` in the first `n` directions. -/
private theorem cutoffOperation_iteratedFDeriv_succ (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ)
    (hbound : ∀ χ, ‖L χ‖ ≤ cutoffBound χ)
    (χ : Cutoff) (a : ℝ^3) (n : ℕ) (m : Fin (n + 1) → ℝ^3) :
    iteratedFDeriv ℝ (n+1) (fun b : ℝ^3 ↦ L (χ.translate b)) a m =
      iteratedFDeriv ℝ n
        (fun b : ℝ^3 ↦ L ((χ.directional (m (Fin.last n))).translate b)) a (Fin.init m) := by
  let F : ℝ^3 → E := fun b ↦ L (χ.translate b)
  have hF : ContDiff ℝ ∞ F := cutoffOperation_contDiff L hadd hsmul hsub hbound χ
  have hDF : fderiv ℝ F = fun b ↦ cutoffDirectionalMap L hadd hsmul (χ.translate b) :=
    funext fun b ↦ (cutoffOperation_hasFDerivAt L hadd hsmul hsub hbound χ b).fderiv
  have H := (ContinuousLinearMap.apply ℝ E (m (Fin.last n))).iteratedFDeriv_comp_left
    (hF.fderiv_right (m := ∞) (by simp)).contDiffAt (x := a) (i := n) (by simp)
  have He := congrArg (fun G ↦ G (Fin.init m)) H
  change iteratedFDeriv ℝ n (fun b ↦ fderiv ℝ F b (m (Fin.last n))) a (Fin.init m) =
    iteratedFDeriv ℝ n (fderiv ℝ F) a (Fin.init m) (m (Fin.last n)) at He
  change iteratedFDeriv ℝ (n+1) F a m = _
  rw [iteratedFDeriv_succ_apply_right, ← He, hDF]
  simp only [cutoffDirectionalMap_apply, Cutoff.directional_translate]

/-- Uniform pointwise bounds of orders n and n+1 control the operator-norm derivative.
The support-volume factor is independent of n. -/
theorem cutoffOperation_iteratedFDeriv_bound (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ)
    (hbound : ∀ χ, ‖L χ‖ ≤ cutoffBound χ)
    (n : ℕ) (χ : Cutoff) (R M₀ M₁ : ℝ)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : ℝ^3) R)
    (h₀ : ∀ x, ‖iteratedFDeriv ℝ n χ.field x‖ ≤ M₀)
    (h₁ : ∀ x, ‖iteratedFDeriv ℝ (n + 1) χ.field x‖ ≤ M₁) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ L (χ.translate b)) a‖ ≤
      3 * cutoffCurlConstant *
        (M₀ + M₁ * (volume (Metric.closedBall (0 : ℝ^3) R)).toReal ^ (1/3 : ℝ)) := by
  induction n generalizing χ M₀ M₁ with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have H := (hbound (χ.translate a)).trans_eq (cutoffBound_translate χ a)
    apply H.trans
    apply cutoffBound_le_of_support χ R M₀ M₁ hs
    · simpa only [norm_iteratedFDeriv_zero] using h₀
    · intro x
      have hx := h₁ x
      change ‖iteratedFDeriv ℝ 1 χ.field x‖ ≤ M₁ at hx
      rwa [norm_iteratedFDeriv_one] at hx
  | succ n ih =>
    have hC : 0 ≤ 3 * cutoffCurlConstant := mul_nonneg (by norm_num) cutoffCurlConstant_pos.le
    have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (h₀ 0)
    have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h₁ 0)
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro m
    rw [cutoffOperation_iteratedFDeriv_succ L hadd hsmul hsub hbound]
    have H := ih (χ.directional (m (Fin.last n)))
      (‖m (Fin.last n)‖ * M₀) (‖m (Fin.last n)‖ * M₁)
      ((χ.directional_support _).trans hs)
      (fun x ↦ (χ.norm_iteratedFDeriv_directional (m (Fin.last n)) x n).trans
        (mul_le_mul_of_nonneg_left (h₀ x) (norm_nonneg _)))
      (fun x ↦ (χ.norm_iteratedFDeriv_directional (m (Fin.last n)) x (n+1)).trans
        (mul_le_mul_of_nonneg_left (h₁ x) (norm_nonneg _)))
    calc
      _ ≤ ‖iteratedFDeriv ℝ n
          (fun b : ℝ^3 ↦ L ((χ.directional (m (Fin.last n))).translate b)) a‖ *
            ∏ i, ‖(Fin.init m) i‖ :=
          (iteratedFDeriv ℝ n
            (fun b : ℝ^3 ↦ L ((χ.directional (m (Fin.last n))).translate b)) a).le_opNorm
                (Fin.init m)
      _ ≤ (3 * cutoffCurlConstant *
          (‖m (Fin.last n)‖ * M₀ + ‖m (Fin.last n)‖ * M₁ *
            (volume (Metric.closedBall (0 : ℝ^3) R)).toReal ^ (1/3 : ℝ))) *
          ∏ i, ‖(Fin.init m) i‖ := mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.init_def]
        ring

end LinearCutoffOperation

end EulerMeanBoundary
