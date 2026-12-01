/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Linear.Duhamel.Weighted.Basic

/-!
# Sign symmetry of the Duhamel solution

The Duhamel solution `U.solution f a₀` of `a' = B a + f`, `a(0) = a₀` is linear in
the pair `(f, a₀)`. Reversing the signs of both data reverses the solution
(`solution_neg`), which is what the parity arguments for the reflected cylinder
problem use.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LinearDuhamel

open Set ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T, E →L[ℝ] E)}

namespace Evolution

/-- Sign reversal of both data reverses the solution. -/
theorem solution_neg (U : Evolution T hT B) (f : C(Icc (0 : ℝ) T, E)) (a₀ : E) :
    U.solution (-f) (-a₀) = -U.solution f a₀ := by
  rw [U.solution_eq_operators, U.solution_eq_operators, map_neg, map_neg, neg_add]

end Evolution

end Euler.LinearDuhamel
