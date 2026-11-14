/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Lp.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integral pairings of time fields

The scalar Bochner inner product is the integral of the product, and for continuous paths it is the
interval integral. Weighted integrals pass to limits under uniform convergence of the states and
strong convergence of the forcing, which carries integral energy inequalities to the limit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TimeLpPairing

open MeasureTheory Set InnerProductSpace Euler.TimeLp
open scoped Topology

/-- The scalar Bochner inner product is the integral of the product. -/
theorem inner_eq_integral (T : ℝ) (a b : TimeLp T ℝ) :
    ⟪a, b⟫_ℝ = ∫ t, a t * b t ∂timeMeasure T := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t ↦ by simp [RCLike.inner_apply, mul_comm]

end Euler.TimeLpPairing
