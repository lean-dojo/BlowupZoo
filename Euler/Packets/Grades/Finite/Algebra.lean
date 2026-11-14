/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Finite graded sums in a small parameter

A packet is a finite sum `∑_{n ≤ M} κⁿ uₙ` in the inverse frequency `κ`, recorded by
`evaluate M κ u`. A bilinear term of two such sums is again a finite sum of degree `2M`, whose grade
`n` is the truncated convolution `∑_{i+j=n} B(uᵢ, vⱼ)`. When the constant grade vanishes, dividing
by `κ` shifts the grades down by one, and when all grades below `K` vanish only the tail from `K`
remains. These identities let the packet residual be computed grade by grade.

## Main definitions

* `evaluate`: the finite sum `∑_{n ≤ M} κⁿ uₙ`
* `truncate`: the coefficients `uₙ` for `n ≤ M`, set to zero above `M`
* `convolution`: grade `n` of the product of two degree-`M` sums: `∑_{i,j ≤ M, i+j=n} B(uᵢ, vⱼ)`

## Main results

* `evaluate_add`: evaluation is additive in the coefficients
* `map_evaluate`: a linear map commutes with evaluation
* `bilinear_evaluate`: the product `B(∑ κⁱuᵢ, ∑ κʲvⱼ)` is the degree-`2M` sum of the convolution
  grades
* `convolution_above`: convolution grades above `2M` vanish
* `inverse_evaluate`: if `u₀ = 0`, then `κ⁻¹ ∑_{n ≤ M} κⁿuₙ = ∑_{n < M} κⁿu_{n+1}`
* `evaluate_eq_tail`: if `uₙ = 0` for `n < K`, the sum is the tail `∑_{K ≤ n ≤ M} κⁿuₙ`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
-/

public section

noncomputable section

namespace Euler.FiniteGrades

open Finset

variable {V W Q : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Q] [Module ℝ Q]

/-- The finite sum `∑_{n ≤ M} κⁿ uₙ`. -/
@[expose] def evaluate (M : ℕ) (κ : ℝ) (u : ℕ → V) : V :=
  ∑ n ∈ range (M+1), κ^n • u n

/-- The coefficients `uₙ` for `n ≤ M`, set to zero above `M`. -/
@[expose] def truncate (M : ℕ) (u : ℕ → V) (n : ℕ) : V := if n ≤ M then u n else 0

/-- Grade `n` of the product of two degree-`M` sums: `∑_{i,j ≤ M, i+j=n} B(uᵢ, vⱼ)`. -/
@[expose] def convolution (M : ℕ) (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u : ℕ → V) (v : ℕ → W) (n : ℕ) : Q :=
  ∑ i ∈ range (M+1), ∑ j ∈ range (M+1), if i+j=n then B (u i) (v j) else 0

/-- Evaluation is additive in the coefficients. -/
theorem evaluate_add (M : ℕ) (κ : ℝ) (u v : ℕ → V) :
    evaluate M κ (fun n ↦ u n+v n) = evaluate M κ u+evaluate M κ v := by
  simp only [evaluate, smul_add, sum_add_distrib]

/-- A linear map commutes with evaluation. -/
theorem map_evaluate (M : ℕ) (κ : ℝ) (L : V →ₗ[ℝ] W) (u : ℕ → V) :
    L (evaluate M κ u) = evaluate M κ (fun n ↦ L (u n)) := by
  simp only [evaluate, map_sum, map_smul]

/-- The product `B(∑ κⁱuᵢ, ∑ κʲvⱼ)` is the degree-`2M` sum of the convolution grades. -/
theorem bilinear_evaluate (M : ℕ) (κ : ℝ) (B : V →ₗ[ℝ] W →ₗ[ℝ] Q)
    (u : ℕ → V) (v : ℕ → W) :
    B (evaluate M κ u) (evaluate M κ v) = evaluate (2*M) κ (convolution M B u v) := by
  calc
    _ = ∑ i ∈ range (M+1), ∑ j ∈ range (M+1), κ^(i+j) • B (u i) (v j) := by
      simp only [evaluate, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_sum, smul_smul, pow_add]
      rw [sum_comm]
      simp only [mul_comm]
    _ = ∑ i ∈ range (M+1), ∑ j ∈ range (M+1),
        ∑ n ∈ range (2*M+1), κ^n • (if i+j=n then B (u i) (v j) else 0) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      have hmem : i+j ∈ range (2*M+1) := by grind
      simp only [smul_ite, smul_zero, sum_ite_eq, hmem, ite_true]
    _ = evaluate (2*M) κ (convolution M B u v) := by
      symm
      unfold evaluate convolution
      simp only [smul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]

/-- Convolution grades above `2M` vanish. -/
theorem convolution_above (M n : ℕ) (hn : 2 * M < n)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u : ℕ → V) (v : ℕ → W) :
    convolution M B u v n = 0 := by
  unfold convolution
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have hne : i+j ≠ n := by grind
  exact ite_eq_right hne

/-- If `u₀ = 0`, the constant convolution grade vanishes. -/
theorem convolution_zero (M : ℕ) (B : V →ₗ[ℝ] W →ₗ[ℝ] Q)
    (u : ℕ → V) (v : ℕ → W) (hu : u 0 = 0) : convolution M B u v 0 = 0 := by
  unfold convolution
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases h : i+j=0
  · have hi : i=0 := by omega
    rw [ite_eq_left h, hi, hu, map_zero, LinearMap.zero_apply]
  · exact ite_eq_right h

/-- If `u₀ = 0`, then `κ⁻¹ ∑_{n ≤ M} κⁿuₙ = ∑_{n < M} κⁿu_{n+1}`. -/
theorem inverse_evaluate (M : ℕ) (κ : ℝ) (hκ : κ ≠ 0) (u : ℕ → V) (hu : u 0 = 0) :
    κ⁻¹ • evaluate M κ u = ∑ n ∈ range M, κ^n • u (n+1) := by
  rw [evaluate, sum_range_succ']
  simp only [pow_zero, one_smul, hu, add_zero, smul_sum, smul_smul]
  apply sum_congr rfl
  intro n _
  congr 1
  rw [pow_succ]
  field_simp [hκ]

/-- If `uₙ = 0` for `n < K`, the sum is the tail `∑_{K ≤ n ≤ M} κⁿuₙ`. -/
theorem evaluate_eq_tail (M K : ℕ) (κ : ℝ) (u : ℕ → V)
    (hzero : ∀ n < K, u n = 0) :
    evaluate M κ u = ∑ n ∈ Ico K (M+1), κ^n • u n := by
  -- For `K > M + 1` both sides vanish.
  by_cases hK : K ≤ M + 1
  swap
  · rw [Ico_eq_empty_of_le (by omega), sum_empty, evaluate]
    exact sum_eq_zero fun n hn ↦ by rw [hzero n (by have := mem_range.mp hn; omega), smul_zero]
  have hz : ∑ n ∈ range K, κ^n • u n = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [hzero n (mem_range.mp hn), smul_zero]
  have h := sum_range_add_sum_Ico (fun n ↦ κ^n • u n) hK
  rw [hz, zero_add] at h
  exact h.symm

end Euler.FiniteGrades
