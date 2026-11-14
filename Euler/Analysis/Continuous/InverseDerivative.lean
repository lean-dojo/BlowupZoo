/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Derivative of a continuous inverse

If `Y` is a continuous local inverse of `X` near `x` and `X` has derivative `J` at `Y x` with a
bounded left inverse `I`, then `Y` has derivative `I` at `x`. Differentiability of `Y` is not an
assumption. This gives the derivative of the inverse particle map `X⁻¹` in §3.2 and §3.8.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 1.6, 11 and 13.1.
-/

public section

noncomputable section

open scoped Topology

namespace Euler.ContinuousInverseDerivative

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous local inverse of a differentiable map is differentiable, with derivative the
left inverse of the Jacobian. -/
theorem hasFDerivAt_inverse
    (X : F → E) (Y : E → F) (x : E)
    (J : F →L[ℝ] E) (I : E →L[ℝ] F)
    (hY : ContinuousAt Y x) (hX : HasFDerivAt X J (Y x))
    (hXY : ∀ᶠ y in 𝓝 x, X (Y y) = y)
    (hI : Function.LeftInverse I J) : HasFDerivAt Y I x := by
  have h := HasFDerivAt.of_comp_of_leftInverse (f'symm := I)
    hY hX (hasFDerivAt_id x) hXY hI
  simpa only [ContinuousLinearMap.comp_id] using h

end Euler.ContinuousInverseDerivative
