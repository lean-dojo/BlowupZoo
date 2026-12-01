/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.Basic
import Euler.Analysis.Energy.Weighted.Convolution
public import Euler.Analysis.Gevrey.Weights
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Gevrey-weighted pressure estimates

Convolution lemmas and the shifted weight kernel, then the weighted inverse estimate.
A sequence obeying the recurrence of the pressure blocks has weighted sum at most `2M` times the
weighted sum of its source, as soon as `4 M ρ Rc ≤ 1`. The estimate is proved once for every
weight whose kernel absorbs the coefficient growth, and applied here to the shifted weight.

## Main results

* `Euler.WeightedPressure.shifted_weight_kernel`: the shifted weight absorbs the binomial and
  factorial growth of the coefficient blocks.
* `Euler.WeightedPressure.weighted_inverse_of_kernel`: the weighted inverse estimate for any
  weight with an absorbing kernel, with a constant independent of the truncation.
* `Euler.WeightedPressure.shifted_weighted_inverse`: its case of the shifted weight.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.WeightedPressure

open Finset Euler.PacketWeights Euler.WeightedConvolution Euler.Gevrey

/-- The strictly lower triangular convolution of nonnegative sequences is bounded by the
product of their sums. -/
private theorem lower_triangle_sum_le_product (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    (∑ n ∈ range (N + 1), ∑ l ∈ range n, a (l + 1) * b (n - (l + 1))) ≤
      (∑ l ∈ range (N + 1), a l) * (∑ j ∈ range (N + 1), b j) :=
  triangular_sum_le_product_of_shift N 1 le_rfl a b ha hb

/-- For `0 ≤ q ≤ 1/2`, convolving with `q^(l+1)` costs at most a factor `2q`. -/
private theorem geometric_lower_triangle (q : ℝ) (hq : 0 ≤ q) (hhalf : q ≤ 1 / 2)
    (N : ℕ) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) :
    (∑ n ∈ range (N + 1), ∑ l ∈ range n, q ^ (l + 1) * b (n - (l + 1))) ≤
      (2 * q) * ∑ j ∈ range (N + 1), b j := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else q ^ n
  have ha : ∀ n, 0 ≤ a n := fun n ↦ by dsimp [a]; split <;> positivity
  have h := lower_triangle_sum_le_product N a b ha hb
  have hsum : (∑ l ∈ range (N + 1), a l) ≤ 2 * q := by
    rw [sum_range_succ']
    simpa [a] using geometric_tail_le_two_mul q hq hhalf N
  simp only [a, Nat.add_one_ne_zero, ↓reduceIte] at h
  exact h.trans (mul_le_mul_of_nonneg_right hsum (sum_nonneg (fun j _ ↦ hb j)))

/-- The shifted Gevrey weight absorbs the binomial and factorial growth of the coefficient
blocks up to `(ρ Rc)^l`. -/
private theorem shifted_weight_kernel (ρ Rc : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (j l : ℕ) (Z : ℝ) (hZ : 0 ≤ Z) :
    ((j + l + 1 : ℕ) : ℝ) * weight ρ (j + l + 1) * ((j + l).choose l : ℝ) *
      (Rc ^ l * (l.factorial : ℝ) ^ 2) * Z ≤
    (ρ * Rc) ^ l * (((j + 1 : ℕ) : ℝ) * weight ρ (j + 1) * Z) := by
  have h := shifted_source_term ρ hρ j l (Rc ^ l * (l.factorial : ℝ) ^ 2) Z
    (by positivity) hZ
  have hw : weight ρ l * (Rc ^ l * (l.factorial : ℝ) ^ 2) = (ρ * Rc) ^ l := by
    unfold weight
    rw [mul_pow]
    field_simp [factorial_cast_ne_zero]
  simpa only [hw] using h

/-- A sequence obeying the recurrence of the pressure blocks has weighted sum at most `2M` times
the weighted sum of its source, for every nonnegative weight `v` whose kernel absorbs the binomial
and factorial growth of the coefficients up to `r ^ l`, as soon as `4 M r ≤ 1`. The constant does
not depend on the truncation `N`. -/
theorem weighted_inverse_of_kernel (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (Rc r M : ℝ) (hr : 0 ≤ r)
    (hkernel : ∀ (j l : ℕ) (Z : ℝ), 0 ≤ Z →
      v (j + l) * ((j + l).choose l : ℝ) * (Rc ^ l * (l.factorial : ℝ) ^ 2) * Z ≤
        r ^ l * (v j * Z))
    (hM : 1 ≤ M) (hsmall : 4 * M * r ≤ 1)
    (N : ℕ) (A F Z : ℕ → ℝ) (hZ : ∀ n, 0 ≤ Z n)
    (hA : ∀ l, 1 ≤ l → l ≤ N → A l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2)
    (hrec : ∀ n ≤ N, Z n ≤ M * (F n + ∑ l ∈ range n,
      (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1)))) :
    (∑ n ∈ range (N + 1), v n * Z n) ≤ 2 * M * ∑ n ∈ range (N + 1), v n * F n := by
  have hhalf : r ≤ 1 / 2 := by nlinarith
  have hcomm : (∑ n ∈ range (N + 1), v n * ∑ l ∈ range n,
      (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1))) ≤
      (2 * r) * ∑ j ∈ range (N + 1), v j * Z j := by
    calc
      _ = ∑ n ∈ range (N + 1), ∑ l ∈ range n,
          v n * (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1)) := by
        simp only [mul_sum, mul_assoc]
      _ ≤ ∑ n ∈ range (N + 1), ∑ l ∈ range n,
          r ^ (l + 1) * (v (n - (l + 1)) * Z (n - (l + 1))) := by
        apply sum_le_sum
        intro n hn
        apply sum_le_sum
        intro l hl
        have hln := mem_range.mp hl
        have hnN : n ≤ N := by have := mem_range.mp hn; omega
        have hcoeff := hA (l + 1) (by omega) (by omega)
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoeff
            (mul_nonneg (hv n) (Nat.cast_nonneg (n.choose (l + 1))))) (hZ (n - (l + 1)))
        have h2 := hkernel (n - (l + 1)) (l + 1) (Z (n - (l + 1))) (hZ _)
        have he : n - (l + 1) + (l + 1) = n := by omega
        exact h1.trans (by simpa only [he] using h2)
      _ ≤ _ := geometric_lower_triangle r hr hhalf N
        (fun j ↦ v j * Z j) (fun j ↦ mul_nonneg (hv j) (hZ j))
  have hs := sum_le_sum (s := range (N + 1)) (fun n hn ↦
    mul_le_mul_of_nonneg_left (hrec n (by have := mem_range.mp hn; omega)) (hv n))
  have hsumid : (∑ n ∈ range (N + 1), v n * (M * (F n + ∑ l ∈ range n,
      (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1))))) =
      M * ((∑ n ∈ range (N + 1), v n * F n) +
        ∑ n ∈ range (N + 1), v n * ∑ l ∈ range n,
          (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1))) := by
    rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ ↦ by ring
  rw [hsumid] at hs
  have hzsum : 0 ≤ ∑ n ∈ range (N + 1), v n * Z n :=
    sum_nonneg (fun n _ ↦ mul_nonneg (hv n) (hZ n))
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hzsum
  have hcomm' := mul_le_mul_of_nonneg_left hcomm (show 0 ≤ M by linarith)
  nlinarith

/-- A shifted Gevrey inverse estimate whose constant is independent of truncation.
The positive-order coefficient terms are absorbed, rather than accumulated with order. -/
theorem shifted_weighted_inverse (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (hM : 1 ≤ M) (hsmall : 4 * M * (ρ * Rc) ≤ 1)
    (N : ℕ) (A F Z : ℕ → ℝ) (hZ : ∀ n, 0 ≤ Z n)
    (hA : ∀ l, 1 ≤ l → l ≤ N → A l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2)
    (hrec : ∀ n ≤ N, Z n ≤ M * (F n + ∑ l ∈ range n,
      (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1)))) :
    (∑ n ∈ range (N + 1), ((n + 1 : ℕ) : ℝ) * weight ρ (n + 1) * Z n) ≤
      2 * M * ∑ n ∈ range (N + 1), ((n + 1 : ℕ) : ℝ) * weight ρ (n + 1) * F n :=
  weighted_inverse_of_kernel (fun n ↦ ((n + 1 : ℕ) : ℝ) * weight ρ (n + 1))
    (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (weight_pos hρ _).le) Rc (ρ * Rc) M
    (mul_nonneg hρ.le hRc) (shifted_weight_kernel ρ Rc hρ hRc) hM hsmall N A F Z hZ hA hrec

end Euler.WeightedPressure

end
