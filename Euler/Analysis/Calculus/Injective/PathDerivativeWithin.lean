/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Calculus.Injective.PathDerivative

/-!
# Closed-interval derivatives through injective maps

The closed-interval version of the injective lifting of path derivatives.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.InjectivePathDerivative

open Set MeasureTheory Euler.VolterraConvolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A continuous stronger-space derivative is even at the interval endpoints. -/
theorem hasDerivWithinAt_of_injective_map (L : E →L[ℝ] F) (hL : Function.Injective L)
    (T : ℝ) (hT : 0 ≤ T) (u f : C(Icc (0 : ℝ) T, E))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r ↦ L (extendPath T hT u r))
      (L (extendPath T hT f t)) t) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT u) (f t) (Icc (0 : ℝ) T) t :=
  Core.IntervalPath.hasDerivWithinAt_of_integral_equation hT u f
    (integral_equation_of_injective_map L hL T hT u f hd) t

end Euler.InjectivePathDerivative
