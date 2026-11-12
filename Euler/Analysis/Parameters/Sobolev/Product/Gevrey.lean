/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Parameters.Sobolev.Algebra.Coefficient

/-!
# Multiplication preserves the radius of fixed-Sobolev word blocks

Only coefficient blocks are compared with the coefficient radius. The input
field's ordered word sum passes directly through the Leibniz estimate. The product estimate needs
the coefficient and field block bounds only at the base parameter (`block_clm_apply_gevrey_at`).
`block_clm_apply_gevrey_of_tensor_bound` starts from a tensor bound on the coefficient instead.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.ParameterWordGevrey

open ContinuousLinearMap Euler.Gevrey Euler.OperatorGevreyCalculus
open scoped ContDiff

variable {P E F ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- A frozen-parameter product estimate. The field radius is unchanged. -/
theorem block_clm_apply_gevrey_at (directions : ι → P) (q : ℕ)
    (A : P → E →L[ℝ] F) (f : P → E)
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (x : P)
    (Rc R C D : ℝ) (hRc : 0 ≤ Rc) (hRcR : Rc ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hcoeff : ∀ n, coefficientBlock directions q A n x ≤ C * majorant Rc 0 n)
    (d : ℕ) (hfield : ∀ n, block directions q f n x ≤ D * majorant R d n)
    (n : ℕ) :
    block directions q (fun y ↦ A y (f y)) n x ≤ (3 * C * D) * majorant R d n := by
  have hR : 0 ≤ R := hRc.trans hRcR
  have hc (k : ℕ) : |coefficientBlock directions q A k x| ≤ C * majorant R 0 k := by
    rw [abs_of_nonneg (coefficientBlock_nonneg directions q A k x)]
    exact (hcoeff k).trans (mul_le_mul_of_nonneg_left
      (majorant_radius_mono Rc R hRc hRcR 0 k) hC)
  have hf' (k : ℕ) : |block directions q f k x| ≤ D * majorant R d k := by
    rw [abs_of_nonneg (block_nonneg directions q f k x)]
    exact hfield k
  have hp := sequence_product_majorant R C D hR hC hD 0 d
    (fun k ↦ coefficientBlock directions q A k x)
    (fun k ↦ block directions q f k x) hc hf' n
  exact (block_clm_apply_le directions q A f hA hf n x).trans
    ((le_abs_self _).trans
        (by simpa only [Nat.zero_add, Euler.JetProductBounds.leibnizConvolution] using hp))

/-- Same-radius Gevrey block bound for `A(y) f(y)` with the coefficient bounded at a radius `Rc
≤ R`. -/
theorem block_clm_apply_gevrey (directions : ι → P) (q : ℕ)
    (A : P → E →L[ℝ] F) (f : P → E)
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (Rc R C D : ℝ) (hRc : 0 ≤ Rc) (hRcR : Rc ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hcoeff : ∀ n x, coefficientBlock directions q A n x ≤ C * majorant Rc 0 n)
    (d : ℕ) (hfield : ∀ n x, block directions q f n x ≤ D * majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (fun y ↦ A y (f y)) n x ≤ (3 * C * D) * majorant R d n :=
  block_clm_apply_gevrey_at directions q A f hA hf x Rc R C D hRc hRcR hC hD
    (fun n ↦ hcoeff n x) d (fun n ↦ hfield n x) n

/-- The product estimate from a tensor bound `‖Dⁿ A‖ ≤ C · majorant Rc 0 n` on the coefficient:
the coefficient blocks of `A` have amplitude `sobolevCoefficientAmplitude ι q Rc C` at the
radius `sobolevCoefficientRadius ι Rc` (`coefficientBlock_of_tensor_bound`), so the blocks of
`y ↦ A y (f y)` are at most `3 · sobolevCoefficientAmplitude ι q Rc C · D · majorant R d n`. -/
theorem block_clm_apply_gevrey_of_tensor_bound (directions : ι → P)
    (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ) (A : P → E →L[ℝ] F) (f : P → E)
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (Rc R C D : ℝ) (hRc : 0 ≤ Rc)
    (hRcR : sobolevCoefficientRadius ι Rc ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hAb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant Rc 0 n)
    (d : ℕ) (hfield : ∀ n x, block directions q f n x ≤ D * majorant R d n) (n : ℕ) (x : P) :
    block directions q (fun y ↦ A y (f y)) n x ≤
      (3 * sobolevCoefficientAmplitude ι q Rc C * D) * majorant R d n :=
  block_clm_apply_gevrey directions q A f hA hf (sobolevCoefficientRadius ι Rc) R
    (sobolevCoefficientAmplitude ι q Rc C) D (sobolevCoefficientRadius_nonneg Rc hRc) hRcR
    (sobolevCoefficientAmplitude_nonneg q Rc C hRc hC) hD
    (coefficientBlock_of_tensor_bound directions hd q A hA Rc C hRc hC hAb) d hfield n x

/-- Sums keep the Gevrey block bound with amplitude `C + D`. -/
theorem block_add_gevrey (directions : ι → P) (q : ℕ)
    (f g : P → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (R C D : ℝ) (d : ℕ)
    (hb : ∀ n x, block directions q f n x ≤ C * majorant R d n)
    (hc : ∀ n x, block directions q g n x ≤ D * majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (f + g) n x ≤ (C + D) * majorant R d n :=
  (block_add_le directions q f g hf hg n x).trans
    (by simpa only [add_mul] using add_le_add (hb n x) (hc n x))

end Euler.ParameterWordGevrey
