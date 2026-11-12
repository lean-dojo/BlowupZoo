/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Lp.Map

/-!
# The continuous-path inclusion is linear

The inclusion of continuous paths into Bochner L² is a bounded real linear map.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TimeLp

open MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous-path inclusion as a real linear map. Both factors are Mathlib's
bounded continuous-function maps: time clamping followed by the finite-measure L² inclusion. -/
@[expose] def pathLpOperator (T : ℝ) (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) T, E) →L[ℝ] TimeLp T E :=
  (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ).comp
    ((BoundedContinuousFunction.compContinuousCLM E ℝ
      ⟨projIcc 0 T hT, continuous_projIcc⟩).comp
        (ContinuousMap.linearIsometryBoundedOfCompact (Icc (0 : ℝ) T) E
            ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

end Euler.TimeLp
