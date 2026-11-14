/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Reconstruction.Spatial.Evaluation

/-!
# Time derivatives of reconstructed fields

If the spatial jets of a family of L² fields up to order `q` have time derivatives, so does the
finite Sobolev array, and for `q = 3` the pointwise values of the smooth representatives have
the representative of the derivative as time derivative.

## Main results

* `hasDerivWithinAt_submodule_iff`: derivatives of submodule-valued paths.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section


namespace Euler.MeanSmoothRepresentative

open MeasureTheory
open scoped ContDiff

/-- A path in a submodule has a derivative within `U` exactly when its coercion does. -/
theorem hasDerivWithinAt_submodule_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (f : ℝ → S) (v : S) (U : Set ℝ) (t : ℝ) :
    HasDerivWithinAt f v U t ↔ HasDerivWithinAt (fun s ↦ (f s : E)) (v : E) U t := by
  rw [hasDerivWithinAt_iff_tendsto, hasDerivWithinAt_iff_tendsto]
  rfl

end Euler.MeanSmoothRepresentative
