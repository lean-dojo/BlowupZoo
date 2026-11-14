/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.Flow.Banach

/-!
# Odd velocities give odd flows

Odd prescribed velocity gives an odd Picard flow and inverse. The symmetry is proved by uniqueness
of the ODE solution.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.BoundedLipschitzFlow.Data

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (V : Euler.BoundedLipschitzFlow.Data E)

/-- An odd velocity has an odd flow. -/
private theorem flow_odd (ho : ∀ t, Function.Odd (V.velocity t)) (s t : ℝ) :
    Function.Odd (V.flow s t) := by
  intro x
  have he := V.flow_unique s (-x) (fun r ↦ -V.flow s r x)
    (fun r ↦ by
      rw [ho r]
      exact (V.flow_hasDerivAt s r x).neg)
    (by rw [V.flow_initial])
  exact (congrFun he t).symm

/-- An odd velocity has an odd forward flow. -/
theorem forward_odd (ho : ∀ t, Function.Odd (V.velocity t)) (t : ℝ) :
    Function.Odd (V.forward t) := V.flow_odd ho 0 t

end Euler.BoundedLipschitzFlow.Data

namespace Euler.SmoothBanachFlow

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

/-- An odd velocity has an odd forward flow. -/
theorem forward_odd (ho : ∀ t, Function.Odd (A.field t : E → E)) (t : ℝ) :
    Function.Odd ((flowData T hT A).forward t) :=
  (flowData T hT A).forward_odd (fun r ↦ ho (projIcc 0 T hT r)) t

end Euler.SmoothBanachFlow
