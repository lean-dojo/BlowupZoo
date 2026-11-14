/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Grades.Finite.Algebra
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Convolution grades as antidiagonal sums

For `n ≤ M`, the truncation at `M` in `convolution` is invisible: grade `n` equals
`∑_{i+j=n} B(uᵢ, vⱼ)` over the antidiagonal, and also `∑_{i ≤ n} B(uᵢ, v_{n−i})`.

## Main results

* `bounded_pairs_eq_antidiagonal`: for `n ≤ M`, the pairs in `[0,M]²` with sum `n` form the
  antidiagonal of `n`
* `convolution_eq_antidiagonal`: for `n ≤ M`, convolution grade `n` is the antidiagonal sum
  `∑_{i+j=n} B(uᵢ, vⱼ)`
* `convolution_eq_range`: for `n ≤ M`, convolution grade `n` is `∑_{i ≤ n} B(uᵢ, v_{n−i})`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
-/

public section

noncomputable section

namespace Euler.FiniteGrades

open Finset Finset.HasAntidiagonal

variable {V W Q : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Q] [Module ℝ Q]

/-- For `n ≤ M`, the pairs in `[0,M]²` with sum `n` form the antidiagonal of `n`. -/
private theorem bounded_pairs_eq_antidiagonal (M n : ℕ) (hn : n ≤ M) :
    ((range (M+1)) ×ˢ (range (M+1))).filter (fun ij ↦ ij.1+ij.2=n) = antidiagonal n := by
  ext ij
  simp only [mem_filter, mem_product, mem_range, mem_antidiagonal]
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨⟨by omega, by omega⟩, h⟩

/-- For `n ≤ M`, convolution grade `n` is the antidiagonal sum `∑_{i+j=n} B(uᵢ, vⱼ)`. -/
private theorem convolution_eq_antidiagonal (M n : ℕ) (hn : n ≤ M)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u : ℕ → V) (v : ℕ → W) :
    convolution M B u v n = ∑ ij ∈ antidiagonal n, B (u ij.1) (v ij.2) := by
  rw [← bounded_pairs_eq_antidiagonal M n hn]
  simp only [sum_filter, sum_product, convolution]

/-- For `n ≤ M`, convolution grade `n` is `∑_{i ≤ n} B(uᵢ, v_{n−i})`. -/
theorem convolution_eq_range (M n : ℕ) (hn : n ≤ M)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u : ℕ → V) (v : ℕ → W) :
    convolution M B u v n = ∑ i ∈ range (n+1), B (u i) (v (n-i)) := by
  rw [convolution_eq_antidiagonal M n hn]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ B (u i) (v j)) n

end Euler.FiniteGrades
