/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Compatibility.Restriction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Derivative-word blocks

The weighted norms of §3.6 are sums over words `I` of the `H^s` norms of `∂^I e`. For a word `w` of
length `n`, `u ↦ ∂^w u` is a bounded linear map `H^{q+n} → H^q`, whose underlying `L²` field is the
derivative coordinate of `u` at `w`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevWordBlocks

open Euler.CylinderSobolevSpace
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- A derivative word as a bounded map `H^{q+n} → H^q`, with its differentiation order. -/
@[expose] def wordBlock (q : ℕ) : (n : ℕ) → (Fin n → Fin 4) →
    SobolevSpace period (q + n) →L[ℝ] SobolevSpace period q
  | 0, _ => ContinuousLinearMap.id ℝ (SobolevSpace period q)
  | n + 1, w =>
    (wordBlock q n (Fin.init w)).comp (derivativeOperator period (q + n) (w (Fin.last n)))

/-- The field underlying a derivative block is its derivative-word coordinate. -/
theorem wordBlock_value (q n : ℕ) (w : Fin n → Fin 4) (u : SobolevSpace period (q + n)) :
    value period (wordBlock period q n w u) = word period u (by omega : n ≤ q + n) w := by
  induction n with
  | zero =>
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    subst w
    rfl
  | succ n ih =>
    change value period (wordBlock period q n (Fin.init w)
      (derivativeOperator period (q+n) (w (Fin.last n)) u)) = _
    rw [ih]
    change u.val ⟨⟨n+1, _⟩, Fin.snoc (Fin.init w) (w (Fin.last n))⟩ = _
    rw [Fin.snoc_init_self]
    rfl

end Euler.SobolevWordBlocks
