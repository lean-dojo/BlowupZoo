/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Endpoint.JointResidualLimits
import NavierStokes.Iteration.Localization.Spacetime.Spatial
import NavierStokes.Iteration.Candidate.FromLimits

/-!
# Lattice representatives for periodized residual limits

The residual limits of Lemmas 10.2 and 10.3 are computed in Lean on the spatially periodic model,
in `MixedPeriodicAssembly`, by moving each point to a lattice translate near the origin. The
translate is `representative x`, which subtracts the nearest integer lattice point from `x`, so
it lies in the inner cube where the periodization agrees with one copy of the cut field. A fixed
spatial translation also maps approach to `(1, x)` from the past onto approach to `(1, x - a)`.

## Main definitions

* `nearestIndex`: the coordinatewise nearest lattice point.
* `representative`: the translate of a point into the cube `|xᵢ| ≤ 1/2`.

## Main results

* `representative_mem_innerCube`: the representative lies in the inner cube of half-width `3/4`.
* `spatial_sub_tendsto_past`: spatial translation preserves approach to time one from the past.
-/

noncomputable section

namespace NavierStokes.PeriodicResidualLimits

open ProblemStatement Set Filter
open scoped Topology ContDiff

/-! ## Nearest lattice representatives -/

/-- The nearest lattice point to `x`, coordinatewise. -/
noncomputable def nearestIndex (x : ℝ^3) : Fin 3 → ℤ := fun i ↦ round (x i)

/-- The translate of `x` into the cube `|xᵢ| ≤ 1/2`, obtained by subtracting the nearest
lattice point. -/
noncomputable def representative (x : ℝ^3) : ℝ^3 :=
  x - CompactForceDecay.integerShift (nearestIndex x)

/-- The representative lies in the inner cube of half-width `3/4`. -/
theorem representative_mem_innerCube (x : ℝ^3) :
    representative x ∈ PeriodicLocalization.innerCube (1 / 4) := by
  intro i
  have h := abs_sub_round (x i)
  change |(representative x) i| < 1 - 1 / 4
  simp only [representative, PiLp.sub_apply, CompactForceDecay.integerShift_apply, nearestIndex]
  linarith

/-- A fixed spatial translation maps approach to `(1, x)` from the past onto approach to
`(1, x - a)`. -/
theorem spatial_sub_tendsto_past (a x : ℝ^3) :
    Tendsto (fun z : SpaceTime ↦ (z.1, z.2 - a))
      (𝓝[SpacetimeEndpoint.openPast 1] (1, x))
      (𝓝[SpacetimeEndpoint.openPast 1] (1, x - a)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (continuous_fst.prodMk
      (continuous_snd.sub continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨hz.1, mem_univ _⟩

end NavierStokes.PeriodicResidualLimits
