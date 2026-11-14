/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Algebra.Basic

/-!
# Grade convolution of field witnesses

The grade `n` part of a product of two grade families is the finite sum over `i + j = n`; it is a
field witness when each term is.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5: the coefficient extraction of (3.35), with sums over `i + j = p`.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set Finset Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

/-- A grade selector and two finite sums preserve raw-field admissibility. -/
def convolution (M n : ℕ) (f : ℕ → ℕ → VectorField) (G : ∀ i j, Field P T (f i j)) :
    Field P T (fun z ↦ ∑ i ∈ range (M+1), ∑ j ∈ range (M+1),
      if i+j=n then f i j z else 0) := by
  classical
  let h (i j : ℕ) : Field P T (if i+j=n then f i j else 0) := by
    by_cases hij : i+j=n
    · simpa only [hij, ite_true] using G i j
    · simpa only [hij, ite_false] using Field.zero P T
  let row (i : ℕ) := Field.finsetSum (range (M+1)) (fun j ↦ if i+j=n then f i j else 0) (h i)
  let total := Field.finsetSum (range (M+1))
    (fun i ↦ ∑ j ∈ range (M+1), if i+j=n then f i j else 0) row
  exact total.congr (fun _ _ _ ↦ by simp only [Finset.sum_apply, ite_apply, Pi.zero_apply])

end Euler.PacketCylinderField.Field
