/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Comparator.Bridge.Periodic

/-!
# The zero datum in the whole-space comparator

The whole-space option (C) needs an initial velocity that is smooth,
divergence-free and has rapidly decaying derivatives. The construction starts
from rest, and the zero field meets these conditions.
The operator translations shared with the periodic option are in
`NavierStokes.Comparator.Bridge.Periodic`.
-/

noncomputable section

namespace NavierStokes.ComparatorBridge

open Set MeasureTheory InnerProductSpace ProblemStatement
open scoped ContDiff Laplacian

/-- The zero velocity field satisfies the comparator's whole-space initial
condition. -/
theorem zero_initial_condition_decay :
    Comparator.InitialVelocityConditionDecay (fun _ : Space ↦ (0 : Space)) := by
  refine ⟨⟨fun x ↦ Comparator.divergence_const 0 x, contDiff_const⟩, ?_⟩
  intro m K
  exact ⟨0, by simp⟩

end NavierStokes.ComparatorBridge
