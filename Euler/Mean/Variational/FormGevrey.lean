/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.OperatorGevreyCalculus

/-!
# Factorial bounds for the mean variational form

In its momentum form the operator of (3.21) is `Dᵀ M - Zᵀ M₁ + L Rᵀ A R`: `D` and `Z` are the
physical derivative and primitive maps, `M` and `M₁` multiply by the frame and by its time
derivative, `R` is the initial trace and `A` the boundary operator. If these six operators depend
on a parameter with factorial bounds, then so does the form, with an amplitude that is polynomial
in theirs. The coefficient amplitudes stay outside the factorial radius, so the bounds compose
with the inverse recurrence of Lemma 3.2. The pressure Hessian and the initial velocity gradient
are not among the six operators.

## Main results

* `momentumForm_bound`: the factorial bound of the form.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3 and Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4 and 8.
-/

public section

noncomputable section

namespace Euler.MeanFormGevrey

open ContinuousLinearMap InnerProductSpace Euler.Gevrey Euler.OperatorGevreyCalculus
  Euler.TransverseGramInverse
open scoped ContDiff

variable {P V W X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Scaling a smooth map by `a` scales its Gevrey amplitude by `|a|`. -/
private theorem scalar_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : P → E) (hf : ContDiff ℝ ∞ f)
    (r C : ℝ) (d : ℕ) (hb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * majorant r d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p ↦ a • f p) x‖ ≤ (|a| *C)*majorant r d n := by
  calc
    _ = |a| *‖iteratedFDeriv ℝ n f x‖ := by
      rw [iteratedFDeriv_const_smul_apply'
          (hf.contDiffAt.of_le (by simp)), norm_smul, Real.norm_eq_abs]
    _ ≤ |a| *(C*majorant r d n) := mul_le_mul_of_nonneg_left (hb n x) (abs_nonneg a)
    _ = _ := by ring

variable (D M Z M₁ : P → V →L[ℝ] W) (R : P → V →L[ℝ] X) (A : P → X →L[ℝ] X) (L : ℝ)

/-- If the six operators of the form `Dᵀ M - Zᵀ M₁ + L Rᵀ A R` have factorial bounds with
amplitudes `C_D`, `C_M`, `C_Z`, `C_{M₁}`, `C_R`, `C_A` at the radius `r`, then the form has the
amplitude `3 C_D C_M + 3 C_Z C_{M₁} + 9 |L| C_R² C_A` at the same radius. -/
theorem momentumForm_bound (hD : ContDiff ℝ ∞ D) (hM : ContDiff ℝ ∞ M) (hZ : ContDiff ℝ ∞ Z)
    (hM₁ : ContDiff ℝ ∞ M₁) (hR : ContDiff ℝ ∞ R) (hA : ContDiff ℝ ∞ A)
    (r CD CM CZ CM₁ CR CA : ℝ) (hr : 0 ≤ r) (hCD : 0 ≤ CD) (hCM : 0 ≤ CM) (hCZ : 0 ≤ CZ)
    (hCM₁ : 0 ≤ CM₁) (hCR : 0 ≤ CR) (hCA : 0 ≤ CA)
    (hDb : ∀ n x, ‖iteratedFDeriv ℝ n D x‖ ≤ CD * majorant r 0 n)
    (hMb : ∀ n x, ‖iteratedFDeriv ℝ n M x‖ ≤ CM * majorant r 0 n)
    (hZb : ∀ n x, ‖iteratedFDeriv ℝ n Z x‖ ≤ CZ * majorant r 0 n)
    (hM₁b : ∀ n x, ‖iteratedFDeriv ℝ n M₁ x‖ ≤ CM₁ * majorant r 0 n)
    (hRb : ∀ n x, ‖iteratedFDeriv ℝ n R x‖ ≤ CR * majorant r 0 n)
    (hAb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ CA * majorant r 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p ↦ (D p).adjoint.comp (M p)-(Z p).adjoint.comp (M₁ p)+
      L • (R p).adjoint.comp ((A p).comp (R p))) x‖ ≤
      (3*CD*CM+3*CZ*CM₁+|L| *(3*CR*(3*CA*CR))) * majorant r 0 n := by
  have hDa := (realAdjoint (U := V) (E := W)).contDiff.comp hD
  have hZa := (realAdjoint (U := V) (E := W)).contDiff.comp hZ
  have hRa := (realAdjoint (U := V) (E := X)).contDiff.comp hR
  have h₀ : ∀ k y, ‖iteratedFDeriv ℝ k (fun p ↦ (D p).adjoint.comp (M p)) y‖ ≤
      (3*CD*CM) * majorant r 0 k := by
    intro k y
    simpa only [Nat.zero_add] using clm_comp_bound (fun p ↦ (D p).adjoint) M hDa hM r CD CM
      hr hCD hCM 0 0 (adjoint_bound D hD r CD hr hCD 0 hDb) hMb k y
  have h₁ : ∀ k y, ‖iteratedFDeriv ℝ k (fun p ↦ (Z p).adjoint.comp (M₁ p)) y‖ ≤
      (3*CZ*CM₁) * majorant r 0 k := by
    intro k y
    simpa only [Nat.zero_add] using clm_comp_bound (fun p ↦ (Z p).adjoint) M₁ hZa hM₁ r CZ CM₁
      hr hCZ hCM₁ 0 0 (adjoint_bound Z hZ r CZ hr hCZ 0 hZb) hM₁b k y
  have hAR : ∀ k y, ‖iteratedFDeriv ℝ k (fun p ↦ (A p).comp (R p)) y‖ ≤
      (3*CA*CR) * majorant r 0 k := by
    intro k y
    simpa only [Nat.zero_add] using clm_comp_bound A R hA hR r CA CR hr hCA hCR 0 0 hAb hRb k y
  have h₂ : ∀ k y, ‖iteratedFDeriv ℝ k (fun p ↦ (R p).adjoint.comp ((A p).comp (R p))) y‖ ≤
      (3*CR*(3*CA*CR)) * majorant r 0 k := by
    intro k y
    simpa only [Nat.zero_add] using clm_comp_bound (fun p ↦ (R p).adjoint)
      (fun p ↦ (A p).comp (R p)) hRa (hA.clm_comp hR) r CR (3*CA*CR) hr hCR (by positivity) 0 0
      (adjoint_bound R hR r CR hr hCR 0 hRb) hAR k y
  have h₃ := scalar_bound L (fun p ↦ (R p).adjoint.comp ((A p).comp (R p)))
    (hRa.clm_comp (hA.clm_comp hR)) r (3*CR*(3*CA*CR)) 0 h₂
  have hsub := sub_bound (fun p ↦ (D p).adjoint.comp (M p)) (fun p ↦ (Z p).adjoint.comp (M₁ p))
    (hDa.clm_comp hM) (hZa.clm_comp hM₁) r (3*CD*CM) (3*CZ*CM₁) 0 h₀ h₁
  exact add_bound (fun p ↦ (D p).adjoint.comp (M p)-(Z p).adjoint.comp (M₁ p))
    (fun p ↦ L • (R p).adjoint.comp ((A p).comp (R p)))
    ((hDa.clm_comp hM).sub (hZa.clm_comp hM₁))
    ((hRa.clm_comp (hA.clm_comp hR)).const_smul L)
    r (3*CD*CM+3*CZ*CM₁) (|L| *(3*CR*(3*CA*CR))) 0 hsub h₃ n x

end Euler.MeanFormGevrey
