/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Words.Blocks

/-!
# Derivative coordinates of word blocks

A word block `wordBlock w` sends an `H^{q+n}` field to its derivative `∂^w u` in `H^q`. The
derivative coordinate of the block at a word `v` is the coordinate of the original field at the
concatenated word.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.SobolevWordBlocks

open Euler.CylinderSobolevSpace

variable (period : ℝ) [Fact (0 < period)]

/-- The coordinate of a word block at `v` is the original coordinate at the concatenated word. -/
theorem wordBlock_word (q n : ℕ) (w : Fin n → Fin 4) (u : SobolevSpace period (q + n))
    {m : ℕ} (hm : m ≤ q) (v : Fin m → Fin 4) :
    word period (wordBlock period q n w u) hm v =
      word period u (by omega : m+n ≤ q+n) (Fin.append v w) := by
  induction n with
  | zero =>
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    subst w
    have he : Fin.append v (Fin.elim0 : Fin 0 → Fin 4) = v := by norm_num
    rw [he]
    rfl
  | succ n ih =>
    change word period (wordBlock period q n (Fin.init w)
      (derivativeOperator period (q+n) (w (Fin.last n)) u)) hm v = _
    rw [ih]
    change u.val ⟨⟨m+n+1, _⟩, Fin.snoc (Fin.append v (Fin.init w)) (w (Fin.last n))⟩ = _
    rw [← Fin.append_snoc, Fin.snoc_init_self]
    rfl

end Euler.SobolevWordBlocks
