/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Calculus.Inverse.Regularity
import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Euler.Analysis.Hilbert.Coercive.Projection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Parameter regularity of the constructed coercive inverse

The positive lower-bound certificate may vary with the parameter and need not
be differentiable. The inverse itself is the operator inverse, so its
regularity depends only on the operator coefficients.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open scoped ContDiff

namespace Euler.HilbertCoerciveParameter

open ContinuousLinearMap InnerProductSpace Euler.CoerciveProjection Euler.InverseRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Changing the coercivity certificate does not affect parameter regularity
of the inverse operator. -/
theorem contDiff_coerciveInverse_variable
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : P → E →L[ℝ] E) (c : P → ℝ) (hc : ∀ x, 0 < c x)
    (hA : ∀ x v, c x * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ)
    {n : ℕ∞ω} (hreg : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x ↦ coerciveInverse (A x) (c x) (hc x) (hA x)) := by
  have hfun : (fun x ↦ coerciveInverse (A x) (c x) (hc x) (hA x)) =
      fun x ↦ (A x).inverse := by
    funext x
    exact coerciveInverse_eq_mapInverse (A x) (c x) (hc x) (hA x)
  rw [hfun, contDiff_iff_contDiffAt]
  intro x
  have he : (coerciveEquiv (A x) (c x) (hc x) (hA x) : E →L[ℝ] E) = A x := by
    ext v
    exact coerciveEquiv_apply (A x) (c x) (hc x) (hA x) v
  have hinv : ContDiffAt ℝ n ContinuousLinearMap.inverse (A x) := by
    rw [← he]
    exact contDiffAt_map_inverse (coerciveEquiv (A x) (c x) (hc x) (hA x))
  exact hinv.comp x hreg.contDiffAt

/-- Forcing-to-solution regularity for a parameterized coercive solve. -/
theorem contDiff_coerciveSolution_variable
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : P → E →L[ℝ] E) (c : P → ℝ) (hc : ∀ x, 0 < c x)
    (hA : ∀ x v, c x * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ)
    (f : P → E) {n : ℕ∞ω} (hreg : ContDiff ℝ n A) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ coerciveInverse (A x) (c x) (hc x) (hA x) (f x)) :=
  (contDiff_coerciveInverse_variable A c hc hA hreg).clm_apply hf

end Euler.HilbertCoerciveParameter
