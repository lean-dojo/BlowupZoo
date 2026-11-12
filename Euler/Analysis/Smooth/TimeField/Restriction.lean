/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.TimeField.Paths.Joint
public import Euler.Analysis.Smooth.Paths.Coefficient.TimeRestriction

/-!
# Restricting smooth time fields

Restriction of a smooth time field preserves the spatial jets and the one-sided time derivative on a
shorter interval.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace SmoothTimeField

open Set Euler.TimeIntervalRestriction
open scoped ContDiff BoundedContinuousFunction

variable {K J E V : Type} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace J] [CompactSpace J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {T S : ℝ} {hT : 0 ≤ T} (hS : 0 ≤ S) (hST : S ≤ T)
  {A B : SmoothTimeField (Icc (0 : ℝ) T) E V}

/-- Time derivatives restrict to initial subintervals. -/
theorem TimeDerivative.restrictInitial (h : TimeDerivative T hT A B) :
    TimeDerivative S hS (A.compTime (initialInclusion T S hST))
      (B.compTime (initialInclusion T S hST)) := by
  intro t x
  have he (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) :
      (A.compTime (initialInclusion T S hST)).realField S hS s x = A.realField T hT s x := by
    exact congrArg (fun f : E →ᵇ V ↦ f x) (initial_extend T S hT hS hST A.field s hs)
  exact ((h (initialInclusion T S hST t) x).mono (Icc_subset_Icc le_rfl hST)).congr_of_mem he
      t.property

end SmoothTimeField
