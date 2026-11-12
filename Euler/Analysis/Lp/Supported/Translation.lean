/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.Translation
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Translation margins of supported sets

For `S ⊆ ℝ³`, `shiftedSet a S = {x | x + a ∈ S}` is the support set of the translates
`x ↦ u (x + a)` of the fields `u` supported in `S`. A compact set `K` inside an open set `Ω` has a
translation neighborhood: `shiftedSet a K ⊆ Ω` for `‖a‖ < δ`
(`compact_support_translation_margin`). This margin is qualitative and does not occur in any
operator-norm constant.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpSupportedTranslation

open Set MeasureTheory ContinuousLinearMap

/-- The exact support set of a translated field. -/
@[expose] def shiftedSet (a : ℝ^3) (S : Set ℝ^3) : Set ℝ^3 := {x | x + a ∈ S}

/-- Compactly supported data have a qualitative translation neighborhood
inside any prescribed larger open support region. -/
theorem compact_support_translation_margin (K Ω : Set ℝ^3) (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hsub : K ⊆ Ω) : ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ^3, ‖a‖ < δ → shiftedSet a K ⊆ Ω := by
  obtain ⟨δ, hδ, hinside⟩ := hK.exists_thickening_subset_open hΩ hsub
  refine ⟨δ, hδ, ?_⟩
  intro a ha x hx
  apply hinside
  apply Metric.mem_thickening_iff.2
  refine ⟨x + a, hx, ?_⟩
  simpa [dist_eq_norm, sub_add_eq_sub_sub] using ha

end Euler.LpSupportedTranslation
