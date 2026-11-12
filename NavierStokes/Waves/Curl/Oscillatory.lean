/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Residual.Stress.Stability
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Coordinates of the Euclidean inner product

The Euclidean inner product on the space of `ProblemStatement`, written in
coordinates as `inner_coordinates`. The triple product `normalCross_triple`
behind the potential (7.38) of Lemma 7.7 uses it to write `|n|²` as a sum of
squares.
-/

noncomputable section

namespace NavierStokes.OscillatoryCurl

open ProblemStatement Set Filter
open scoped Topology BigOperators ContDiff InnerProductSpace

/-- The Euclidean inner product in coordinates. -/
theorem inner_coordinates (u v : ℝ^3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

end NavierStokes.OscillatoryCurl
