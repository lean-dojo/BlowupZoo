/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The reflection in a line keeps the norm

The map `w ↦ -w + (2 ⟪k, w⟫ / ‖k‖²) k` fixes the component of `w` along `k` and reverses the
component orthogonal to `k`, so it does not change the length of `w`. The lemma is
`Core.norm_lineReflection`: `‖-w + (2 * ⟪k, w⟫ / ‖k‖ ^ 2) • k‖ = ‖w‖` for all `k` and `w` of a real
inner product space. `Euler.Torus.Launch.FirstWaveInitialization` and
`Euler.Torus.Amplification.AmplitudeStrainError` use it for the amplitude equation of a plane wave,
where this map is applied to the velocity gradient times the amplitude.

## Motivation

Does the map `w ↦ -w + (2 ⟪k, w⟫ / ‖k‖²) k` change the length of `w`? The amplitude of a plane wave
with wave vector `k` in an incompressible flow obeys an equation whose right-hand side is this map
applied to the strain times the amplitude. The two Euler proofs of level 6 use the answer to bound
the growth of the amplitude: the proof on `ℝ³` (question `euler-blowup`) for the tangent of the
source of a packet, and the proof on the torus for the moving amplitude and for the first wave.
Each proved it for itself. This module states it once.

## The idea

The map is the reflection in the line spanned by `k`: it fixes the component of `w` along `k` and
changes the sign of the component orthogonal to `k`. A reflection is a linear isometry, so it
keeps the norm. Mathlib has the reflection in a subspace and its formula for a line; the formula
here is that one with the scalars collected.

## Main results

* **lemma** `Core.norm_lineReflection`: `‖-w + (2 * ⟪k, w⟫ / ‖k‖ ^ 2) • k‖ = ‖w‖` for all `k`, `w`
  of a real inner product space.

## Relations

The proof is Mathlib's `Submodule.reflection_singleton_apply` and the fact that a linear isometry
keeps the norm. For `k = 0` both sides are `‖w‖`, since Lean divides by zero to zero. The lemma
and its proof are those of the proof on `ℝ³`, where the lemma stood in
`Euler.Packets.Flow.ShortTime.PhysicalGrowth` under the name `normal_reflection_norm`. It is
used there and in `Euler.Packets.Pressure.Bounds.FirstPressureSign` (the proof on `ℝ³`), and in
`Euler.Torus.Amplification.AmplitudeStrainError` and `Euler.Torus.Launch.FirstWaveInitialization`
(the proof on the torus), which each had a private lemma with the same statement.

## What stays open

Nothing about the statement. The lemma is general geometry and belongs in a library below this
repository.
-/

public section

namespace Core

open scoped InnerProductSpace

/-- The reflection in the line spanned by `k` keeps the norm:
`‖-w + (2 * ⟪k, w⟫ / ‖k‖ ^ 2) • k‖ = ‖w‖` for all `k`, `w` of a real inner product space. The
right-hand side of the amplitude equation of a plane wave in an incompressible flow has this form,
so the lemma bounds the growth of the amplitude by the strain. The proof: the vector on the left is
Mathlib's reflection of `w` in the line `ℝ ∙ k` (`Submodule.reflection_singleton_apply`), and a
reflection is a linear isometry. -/
theorem norm_lineReflection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k w : E) :
    ‖-w + (2 * ⟪k, w⟫_ℝ / ‖k‖ ^ 2) • k‖ = ‖w‖ := by
  rw [← ((ℝ ∙ k).reflection).norm_map w, Submodule.reflection_singleton_apply]
  congr 1
  simp only [RCLike.ofReal_real_eq_id, id]
  module

end Core
