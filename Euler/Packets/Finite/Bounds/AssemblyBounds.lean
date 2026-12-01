/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Finite.FieldAlgebra
public import Euler.Packets.Profile.CoarseBounds

/-!
# Word bounds for finite assembly

Finite coefficient families are truncated and assembled from velocity
grades and correctors. These operations keep uniform word bounds, including
at the zero grade and at the terminal grade: grades with amplitude
`2A^(2i)` and correctors with amplitude `A^(2i)` assemble to amplitude
`3A^(2n)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set Euler.PacketProfileRecursion Euler.PacketShiftArithmetic

variable {P T : ℝ} [Fact (0 < P)]

/-- Truncating a family at `M` keeps each word bound, since the grades above
`M` are zero. -/
theorem wordBound_truncateFamily (M : ℕ) (f : ℕ → VectorField)
    (G : ∀ i, i ≤ M → Field P T (f i)) (q : ℕ) (R : ℝ) (A : ℕ → ℝ) (d : ℕ → ℕ)
    (hR : 0 ≤ R) (hA : ∀ i, 0 ≤ A i)
    (hG : ∀ i (hi : i ≤ M), (G i hi).WordBound q R (A i) (d i)) (n : ℕ) :
    (truncateFamily M f G n).WordBound q R (A n) (d n) := by
  by_cases hn : n ≤ M
  · simp only [truncateFamily, dite_eq_left hn]
    exact hG n hn
  · simp only [truncateFamily, dite_eq_right hn]
    exact (wordBound_zero P T q R (d n)).mono_amplitude hR (hA n)

/-- If the velocity grades have amplitude `2A^(2i)` and the correctors
`A^(2i)`, the assembled grades have amplitude `3A^(2n)`, with the same high
shift. -/
theorem wordBound_assembleFamily (M : ℕ) (f c : ℕ → VectorField)
    (G : ∀ i, i ≤ M → Field P T (f i)) (H : ∀ i, i ≤ M → Field P T (c i))
    (R A : ℝ) (hR : 1 ≤ R) (hA : 1 ≤ A)
    (hG : ∀ i (hi : i ≤ M), (G i hi).WordBound 6 R (2 * A ^ (2 * i)) (highShift i))
    (hH : ∀ i (hi : i ≤ M), (H i hi).WordBound 6 R (A ^ (2 * i)) (highShift i)) (n : ℕ) :
    (assembleFamily M f c G H n).WordBound 6 R (3*A^(2*n)) (highShift n) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hg := wordBound_truncateFamily M f G 6 R (fun i ↦ 2*A^(2*i)) highShift
    (zero_le_one.trans hR) (fun i ↦ mul_nonneg (by norm_num) (pow_nonneg hA0 _)) hG
  have hh := wordBound_truncateFamily M c H 6 R (fun i ↦ A^(2*i)) highShift
    (zero_le_one.trans hR) (fun i ↦ pow_nonneg hA0 _) hH
  cases n with
  | zero =>
      exact (hg 0).mono_amplitude (zero_le_one.trans hR) (by norm_num)
  | succ n =>
      have hshift : highShift n ≤ highShift (n+1) := by unfold highShift; omega
      have hp : A^(2*n) ≤ A^(2*(n+1)) := pow_le_pow_right₀ hA (by omega)
      have hnext := (hh n).mono_shift hR (pow_nonneg hA0 _) hshift
      have hs := (hg (n+1)).add hnext
      exact hs.mono_amplitude (zero_le_one.trans hR) (by nlinarith)

end Euler.PacketCylinderField.Field
