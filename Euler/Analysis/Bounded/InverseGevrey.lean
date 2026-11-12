/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.Basic
public import Euler.Analysis.Hilbert.Coercive.Gevrey

/-!
# Derivative estimates for bounded inverses on normed spaces

The triangular derivative estimate for the inverse of a smooth operator family only needs a bounded
left inverse of the frozen operator. Differentiating `A(t) u(t) = f(t)` and solving for the top
derivative expresses `u⁽ⁿ⁾` through lower derivatives, and induction gives factorial bounds. Working
on a normed space lets the same estimate apply to continuous path spaces with the uniform norm as
well as to the Hilbert spaces of the mean inverse in §3.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.BoundedInverseGevrey

open ContinuousLinearMap Finset Euler.Gevrey Euler.HilbertCoerciveGevrey
open scoped ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth solutions of an invertible operator family satisfy the same
factorial estimate, using the frozen inverse bound. -/
theorem solution_gevrey
    (A : P → E →L[ℝ] E) (u f : P → E)
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (heq : ∀ x, A x (u x) = f x)
    (inverse : P → E →L[ℝ] E) (hleft : ∀ x v, inverse x (A x v) = v)
    (I C D M Rc R : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hM : 1 ≤ M) (hMC : I * C ≤ M) (hMD : I * D ≤ M)
    (hRc : 0 ≤ Rc) (hR : 2 * M * (Rc + 1) ≤ R)
    (hinverse : ∀ x, ‖inverse x‖ ≤ I)
    (hcoeff : ∀ j x, ‖iteratedFDeriv ℝ (j + 1) A x‖ ≤
      C * (Rc ^ (j + 1) * ((j + 1).factorial : ℝ) ^ 2))
    (d : ℕ) (hforce : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ D * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n u x‖ ≤ majorant R (d + 1) n := by
  have hR0 : 0 ≤ R := by nlinarith
  apply triangular_inverse_majorant M Rc R hM hRc hR d
    (fun k ↦ majorant R d k) (fun k ↦ ‖iteratedFDeriv ℝ k u x‖) (fun _ ↦ le_rfl) _ n
  intro k
  let S : ℝ := ∑ j ∈ range k, (k.choose (j + 1) : ℝ) * Rc ^ (j + 1) *
    ((j + 1).factorial : ℝ) ^ 2 * ‖iteratedFDeriv ℝ (k - (j + 1)) u x‖
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hsum : (∑ j ∈ range k,
      (k.choose (j + 1) : ℝ) * ‖iteratedFDeriv ℝ (j + 1) A x‖ *
        ‖iteratedFDeriv ℝ (k - (j + 1)) u x‖) ≤ C * S := by
    dsimp [S]
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcoeff j x) (by positivity : (0 : ℝ) ≤ k.choose (j + 1)))
      (norm_nonneg (iteratedFDeriv ℝ (k - (j + 1)) u x))
    convert h using 1
    ring
  have hrec := derivative_recurrence A u f hA hu hf heq x (inverse x) (hleft x) k
  have hb : ‖iteratedFDeriv ℝ k u x‖ ≤ I * (D * majorant R d k + C * S) := by
    apply hrec.trans
    exact (mul_le_mul_of_nonneg_left (add_le_add (hforce k x) hsum) (norm_nonneg (inverse x))).trans
      (mul_le_mul_of_nonneg_right (hinverse x)
        (add_nonneg (mul_nonneg hD (majorant_nonneg R hR0 d k)) (mul_nonneg hC hS)))
  have ha := mul_le_mul_of_nonneg_right hMC hS
  have hf' := mul_le_mul_of_nonneg_right hMD (majorant_nonneg R hR0 d k)
  change ‖iteratedFDeriv ℝ k u x‖ ≤ M * (majorant R d k + S)
  nlinarith

end Euler.BoundedInverseGevrey
