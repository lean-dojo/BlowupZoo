/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Hilbert.Coercive.Parameter

public import Euler.Analysis.Time.Lp.Gram.Inverse
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Uniform factorial estimates for the time Gram inverse

The lower frame bound and coefficient derivatives give the estimates
for the inverse appearing in the strong acceleration equation. No derivative
bounds on a pre-existing inverse are assumed.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open scoped ContDiff

namespace Euler.TimeLpGramGevrey

open Set InnerProductSpace ContinuousLinearMap Euler.TimeLp Euler.TimeLpGramInverse
  Euler.HilbertCoerciveParameter

/-- A polynomial top constant for coefficient amplitude `3 C²` and forcing amplitude `D`. -/
@[expose] def gramCost (c C D : ℝ) : ℝ := 1 + c⁻¹ * (3 * C ^ 2 + D + 1)

variable {P U E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Gram solve is the smoothly parameterized coercive solution. -/
theorem gramSolution_contDiff (T : ℝ) (hT : 0 ≤ T)
    (Q : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c * ‖v‖ ^ 2 ≤ ‖Q x t v‖ ^ 2)
    (f : P → TimeLp T U) {n : ℕ∞ω} (hQ : ContDiff ℝ n Q) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ gramSolver T hT (Q x) c hc (hLower x) (f x)) :=
  contDiff_coerciveSolution_variable (fun x ↦ gramOperator T hT (Q x)) (fun _ ↦ c)
    (fun _ ↦ hc) (fun x ↦ gramOperator_coercive T hT (Q x) c (hLower x)) f
    (gramOperator_contDiff T hT Q hQ) hf

end Euler.TimeLpGramGevrey
