/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Sobolev.Word.Bounds

/-!
# Tensor norms and word bounds

The tensor norm `tensorNorm s A = ∑_{n ≤ s} ‖∇ⁿA‖₂` agrees with the real tensor Sobolev norm
`realTensorSobolevNorm` of `Euler.Analysis.Sobolev.Embedding.Smooth`. At order three it is
comparable to the word quantities: there are `40 = 1+3+9+27` words of length at most three. So
`tensorNorm 3 A ≤ 40·M` under a three-word bound `M`, and `E₃ ≤ 40·(tensorNorm 3 A)²`. These
comparisons connect the word energies of §5.1 with the Sobolev norms of the embedding theorems.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field Euler.SmoothSobolev Finset

/-- The tensor Sobolev norm `∑_{n ≤ s} ‖∇ⁿA‖₂`. -/
@[expose] def tensorNorm (s : ℕ) (A : SmoothL2Field ℝ^3) : ℝ := ∑ n ∈ range (s + 1), ‖A.jetLp n‖

/-- The tensor norm equals the real tensor Sobolev norm. -/
theorem tensorNorm_eq (s : ℕ) (A : SmoothL2Field ℝ^3) :
    tensorNorm s A = realTensorSobolevNorm 3 s A.field := by
  simp only [tensorNorm, realTensorSobolevNorm, norm_jetLp]

/-- The tensor norm is nonnegative. -/
theorem tensorNorm_nonneg (s : ℕ) (A : SmoothL2Field ℝ^3) : 0 ≤ tensorNorm s A :=
  sum_nonneg (fun _ _ ↦ norm_nonneg _)

/-- The tensor norm of order `s` is an `s`-word bound. -/
theorem wordBound_tensorNorm (s : ℕ) (A : SmoothL2Field ℝ^3) :
    WordBound s (tensorNorm s A) A := by
  intro n hn w
  exact (wordField_toLp_norm_le A w).trans
    (single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_range.mpr (by omega)))

/-- `tensorNorm 3 A ≤ 40·M` under a three-word bound `M`. -/
theorem tensorNorm_three_le (A : SmoothL2Field ℝ^3) (M : ℝ) (hA : WordBound 3 M A) :
    tensorNorm 3 A ≤ 40 * M := by
  calc
    _ ≤ ∑ n ∈ range 4, (3 : ℝ) ^ n * M := sum_le_sum
      (fun n hn ↦ wordBound_jet_norm hA (by have := mem_range.mp hn; omega))
    _ = _ := by norm_num [sum_range_succ]; ring

/-- `tensorNorm 3 A ≤ 40·√E₃(A)`. -/
theorem tensorNorm_le_sqrt_energy (A : SmoothL2Field ℝ^3) :
    tensorNorm 3 A ≤ 40 * Real.sqrt (wordEnergy 3 A) :=
  tensorNorm_three_le A _ (wordBound_sqrt_energy 3 A)

/-- `E₃(A) ≤ 40·(tensorNorm 3 A)²`. -/
theorem energy_le_tensorNorm_sq (A : SmoothL2Field ℝ^3) :
    wordEnergy 3 A ≤ 40 * (tensorNorm 3 A) ^ 2 := by
  have hA := wordBound_tensorNorm 3 A
  calc
    _ ≤ ∑ n ∈ range 4, ∑ _w : Fin n → Fin 3, (tensorNorm 3 A) ^ 2 := by
      apply sum_le_sum
      intro n hn
      apply sum_le_sum
      intro w _
      exact pow_le_pow_left₀ (norm_nonneg _) (hA n (by have := mem_range.mp hn; omega) w) 2
    _ = _ := by norm_num [sum_range_succ]; ring

end EulerOrdinarySobolev
