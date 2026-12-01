/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Bounded.Flow.Continuity

/-!
# Translation equivariance of periodic flows

If the velocity is invariant under translation by `c`, ODE uniqueness shows that the flow commutes
with that translation. This is used for flows on the periodic cylinder.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.BoundedLipschitzFlow.Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (V : Euler.BoundedLipschitzFlow.Data E)

/-- A velocity invariant under translation by `c` has a flow that commutes with translation by
`c`. -/
theorem flow_add_eq (c : E) (hc : ∀ t x, V.velocity t (x + c) = V.velocity t x)
    (s t : ℝ) (x : E) : V.flow s t (x + c) = V.flow s t x + c := by
  have h := V.flow_unique s (x + c) (fun r ↦ V.flow s r x + c)
    (fun r ↦ by simpa only [hc] using (V.flow_hasDerivAt s r x).add_const c)
    (by rw [V.flow_initial])
  exact (congrFun h t).symm

end Euler.BoundedLipschitzFlow.Data
