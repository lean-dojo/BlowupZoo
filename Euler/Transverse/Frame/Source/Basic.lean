/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Frame.Coordinates
import Mathlib.Tactic.Positivity.Finset

/-!
# The reference-plane embedding

The frame `Q = F R⊥` of §3.4 is built from the linear isometry `R⊥` of the coordinate space onto
the reference plane `m₀⊥`, followed by the inclusion into the ambient space.

## Main definitions

* `referenceEmbedding`: the embedding `R⊥` of the coordinate space into the ambient space.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransverseSourceFrame

open Set InnerProductSpace ContinuousLinearMap MeasureTheory Euler.TransverseFrameCoordinates

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (m₀ : E) (R : U ≃ₗᵢ[ℝ] referencePlane m₀)

/-- The embedding `R⊥` of the coordinate space onto `m₀⊥`, followed by the inclusion. -/
@[expose] def referenceEmbedding : U →L[ℝ] E :=
  (referencePlane m₀).subtypeL.comp R.toContinuousLinearEquiv.toContinuousLinearMap

end Euler.TransverseSourceFrame
