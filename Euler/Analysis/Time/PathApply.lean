/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Lp.Multiplier

/-!
# Operator paths applied to field paths

A continuous operator path applied pointwise to a continuous field path is again a continuous path,
and the action is compatible with the inclusion into Bochner L². Strong L² convergence of field
paths survives a fixed continuous operator path.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TimeLp

open Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The pointwise action of a continuous operator path on a continuous field path. -/
@[expose] def timePathApply (T : ℝ) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (u : C(Icc (0 : ℝ) T, E)) : C(Icc (0 : ℝ) T, F) :=
  ⟨fun t ↦ A t (u t), A.continuous.clm_apply u.continuous⟩

/-- Strong L² convergence of continuous field paths survives a fixed continuous time-dependent
operator. -/
theorem timePathApply_tendsto (T : ℝ) (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (u : ℕ → C(Icc (0 : ℝ) T, E)) (U : TimeLp T E)
    (hu : Filter.Tendsto (fun n ↦ pathLp T hT (u n)) Filter.atTop (𝓝 U)) :
    Filter.Tendsto (fun n ↦ pathLp T hT (timePathApply T A (u n))) Filter.atTop
      (𝓝 (timeMultiplier T hT A U)) := by
  have h := (timeMultiplier T hT A).continuous.continuousAt.tendsto.comp hu
  exact h.congr fun n ↦ timeMultiplier_pathLp T hT A (u n)

end Euler.TimeLp
