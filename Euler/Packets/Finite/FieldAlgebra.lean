/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Time.Algebra
public import Euler.Packets.Field.Jet.Assembly

/-!
# Cylinder fields for truncation, assembly and finite sums

The finite approximate solution is built from coefficient families by three
operations: truncation above grade `M`, assembly of `f_n` with the corrector
`c_{n-1}`, and evaluation of the finite sum `∑ κ^i f_i`. Each operation
gives a continuous cylinder field, and time derivatives pass through it.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Finset Euler.PacketPointJets Euler.PacketProfileRecursion Euler.FiniteGrades

variable {P T : ℝ} [Fact (0 < P)]

namespace Field

/-- The cylinder field of the truncated family: the given field up to grade `M` and zero above
it. -/
@[expose] def truncateFamily (M : ℕ) (f : ℕ → VectorField)
    (G : ∀ i, i ≤ M → Field P T (f i)) (n : ℕ) : Field P T (truncate M f n) := by
  by_cases hn : n ≤ M
  · exact (G n hn).congr (fun _ _ _ ↦ by rw [truncate_of_le M n f hn])
  · exact (Field.zero P T).congr (fun _ _ _ ↦ by rw [truncate_of_gt M n f (by omega)])

/-- The cylinder field of the assembled coefficient at grade `n`: the truncated `f_n` plus the
truncated corrector `c_{n-1}`. -/
@[expose] def assembleFamily (M : ℕ) (f c : ℕ → VectorField)
    (G : ∀ i, i ≤ M → Field P T (f i)) (H : ∀ i, i ≤ M → Field P T (c i)) :
    (n : ℕ) → Field P T (assemble M f c n)
  | 0 => (truncateFamily M f G 0).congr (fun _ _ _ ↦ by simp only [assemble, shiftUp, add_zero])
  | n+1 => (truncateFamily M f G (n+1)).add (truncateFamily M c H n)

/-- The cylinder field of the finite sum `∑_{i ≤ M} κ^i f_i`. -/
@[expose] def evaluateFamily (M : ℕ) (κ : ℝ) (f : ℕ → VectorField) (G : ∀ i, Field P T (f i)) :
    Field P T (fieldSum M κ f) :=
  (Field.finsetSum (range (M+1)) (fun i ↦ κ^i • f i) (fun i ↦ (G i).smul (κ^i))).congr
    (fun _ _ _ ↦ by simp only [fieldSum, evaluate, Finset.sum_apply, Pi.smul_apply])

end Field

namespace TimeDerivative

variable {hT : 0 ≤ T}

/-- Time derivatives pass through truncation. -/
theorem truncateFamily (M : ℕ) (f f' : ℕ → VectorField)
    (G : ∀ i, i ≤ M → Field P T (f i)) (G' : ∀ i, i ≤ M → Field P T (f' i))
    (hG : ∀ i (hi : i ≤ M), TimeDerivative hT (G i hi) (G' i hi)) (n : ℕ) :
    TimeDerivative hT (Field.truncateFamily M f G n) (Field.truncateFamily M f' G' n) := by
  by_cases hn : n ≤ M
  · simp only [Field.truncateFamily, dite_eq_left hn]
    exact hG n hn
  · simp only [Field.truncateFamily, dite_eq_right hn]
    exact Field.zero_time hT

/-- Time derivatives pass through assembly. -/
theorem assembleFamily (M : ℕ) (f f' c c' : ℕ → VectorField)
    (G : ∀ i, i ≤ M → Field P T (f i)) (G' : ∀ i, i ≤ M → Field P T (f' i))
    (H : ∀ i, i ≤ M → Field P T (c i)) (H' : ∀ i, i ≤ M → Field P T (c' i))
    (hG : ∀ i (hi : i ≤ M), TimeDerivative hT (G i hi) (G' i hi))
    (hH : ∀ i (hi : i ≤ M), TimeDerivative hT (H i hi) (H' i hi)) (n : ℕ) :
    TimeDerivative hT (Field.assembleFamily M f c G H n) (Field.assembleFamily M f' c' G' H' n) :=
        by
  cases n with
  | zero => exact truncateFamily M f f' G G' hG 0
  | succ n => exact (truncateFamily M f f' G G' hG (n+1)).add (truncateFamily M c c' H H' hH n)

/-- Time derivatives pass through the finite sum `∑ κ^i f_i`. -/
theorem evaluateFamily (M : ℕ) (κ : ℝ) (f f' : ℕ → VectorField)
    (G : ∀ i, Field P T (f i)) (G' : ∀ i, Field P T (f' i))
    (hG : ∀ i, TimeDerivative hT (G i) (G' i)) :
    TimeDerivative hT (Field.evaluateFamily M κ f G) (Field.evaluateFamily M κ f' G') :=
  finsetSum (range (M+1)) (fun i ↦ κ^i • f i) (fun i ↦ κ^i • f' i)
    (fun i ↦ (G i).smul (κ^i)) (fun i ↦ (G' i).smul (κ^i)) (fun i _ ↦ (hG i).smul (κ^i))

end TimeDerivative
end Euler.PacketCylinderField
