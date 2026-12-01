/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Mild.WordEquation
public import Euler.Analysis.Sobolev.Words.Blocks

/-!
# Bounded derivative word blocks

The energy estimate of §3.6 differentiates the equation along derivative words `∂^λ ∂^J` up to the
top order. A word of length `n` is a bounded map `H^q → H^p` when `p + n ≤ q`. It has the expected
underlying derivative and commutes with the heat flow.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.MildTopWord

open Euler.CylinderSobolevSpace Euler.SobolevHeat Euler.SobolevWordBlocks
open scoped NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- A bounded derivative block with an arbitrary available Sobolev margin. -/
@[expose] def boundedWordBlock (p n : ℕ) {q : ℕ} (h : p + n ≤ q) (w : Fin n → Fin 4) :
    SobolevSpace period q →L[ℝ] SobolevSpace period p :=
  (wordBlock period p n w).comp (restrictOperator period h)

/-- A bounded block has the exact underlying derivative word. -/
theorem boundedWordBlock_value (p n : ℕ) {q : ℕ} (h : p + n ≤ q) (w : Fin n → Fin 4)
    (u : SobolevSpace period q) :
    value period (boundedWordBlock period p n h w u) = word period u (by omega : n ≤ q) w := by
  change value period (wordBlock period p n w (restrictOperator period h u)) = _
  rw [wordBlock_value]
  rfl

/-- Every bounded word block commutes with the heat semigroup. -/
theorem boundedWordBlock_heat (p n : ℕ) {q : ℕ} (h : p + n ≤ q) (w : Fin n → Fin 4)
    (v : ℝ≥0) (u : SobolevSpace period q) :
    boundedWordBlock period p n h w (heatOperator period q v u) =
      heatOperator period p v (boundedWordBlock period p n h w u) := by
  apply value_injective period
  rw [boundedWordBlock_value, heatOperator_value, boundedWordBlock_value]
  rfl

end Euler.MildTopWord
