/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.Sobolev.Algebra.Scaling
public import Euler.Analysis.Parameters.Sobolev.Algebra.Coefficient

/-!
# Finite sums of block bounds

Blocks of a finite sum of fields are at most the sum of their blocks, so external-word estimates
pass to finite sums with the same radius.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.ParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Blocks of a finite sum are at most the sum of the blocks. -/
theorem block_finset_sum_le (directions : ι → P) (q : ℕ) (s : Finset κ) (f : κ → P → E)
    (hf : ∀ k ∈ s, ContDiff ℝ ∞ (f k)) (n : ℕ) (x : P) :
    block directions q (∑ k ∈ s, f k) n x ≤ ∑ k ∈ s, block directions q (f k) n x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    change block directions q (fun _ : P ↦ (0 : E)) n x ≤ 0
    rw [block_zero_function]
  | @insert k s hks ih =>
    rw [sum_insert hks, sum_insert hks]
    have hs : ContDiff ℝ ∞ (∑ j ∈ s, f j) := by
      have he : (∑ j ∈ s, f j) = fun y ↦ ∑ j ∈ s, f j y := by
        funext y
        exact Finset.sum_apply y s f
      rw [he]
      exact ContDiff.sum (fun j hj ↦ hf j (mem_insert_of_mem hj))
    exact (block_add_le directions q (f k) (∑ j ∈ s, f j)
      (hf k (mem_insert_self k s)) hs n x).trans
      (add_le_add (le_refl _) (ih (fun j hj ↦ hf j (mem_insert_of_mem hj))))

end Euler.ParameterWordGevrey
