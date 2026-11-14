/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import Euler.Analysis.Smooth.TimeField.Calculus.Linear

/-!
# Contractions of smooth coefficient paths

Composing a smooth time field `A : K → (E →ᵇ V)` with a bounded linear map
`L : V →L[ℝ] W` of norm at most one gives the field `L ∘ A`, and every pointwise
bound on the spatial derivatives of `A` passes to `L ∘ A` unchanged:
`‖Dⁿ(L ∘ A t) x‖ ≤ ‖L‖ ‖Dⁿ(A t) x‖ ≤ C`. The transverse frame restrictions and the
normal components of the source coefficients are contractions of this kind, and
they use `map_derivative_bound` to inherit the coefficient bounds.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

namespace SmoothTimeField

open scoped ContDiff BoundedContinuousFunction

variable {K : Type*} {E V W : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A linear map of norm at most one preserves every pointwise bound on the spatial
derivatives of a smooth time field: if `‖Dⁿ(A t) x‖ ≤ C` for all `t, x`, then
`‖Dⁿ(L ∘ A t) x‖ ≤ C`. -/
theorem map_derivative_bound (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) (A : SmoothTimeField K E V)
    (n : ℕ) (C : ℝ)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n (A.field t : E → V) x‖ ≤ C) (t : K) (x : E) :
    ‖iteratedFDeriv ℝ n ((map L A).field t : E → W) x‖ ≤ C := by
  have h := L.norm_iteratedFDeriv_comp_left ((A.smooth t).contDiffAt (x := x)) (n := n) (by simp)
  exact h.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
    (by simpa only [one_mul] using hb t x))

end SmoothTimeField
