/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpace

/-!
# A global solution with unit viscosity restricts to every time interval `[0, T]`

## Motivation

The conclusion of the fractional theorem speaks of solutions on `[0, ∞)` with the equations
for `t > 0`. The uniqueness and regularity statements are written for solutions on `[0, T]`.
This module links the two definitions. It serves the end of the analogue with fractional
dissipation on `ℝ³` (question `unforced`).

## The idea

`IsFractionalSolution α 1 u₀ u p` gives smoothness on `[0, ∞) × ℝ³`, which restricts to
`[0, T] × ℝ³`, and the momentum equation for `t > 0` with the factor `ν = 1`. The structure
`FracSolutionOn` asks for zero divergence on the closed interval. For `t > 0` this is part
of the hypothesis; at `t = 0` it is the zero divergence of the datum, since `u 0 = u₀`.

## Main results

* **all** `Breakdown.fracRestrict`: `FracRestrictStatement`: if
  `IsFractionalSolution α 1 u₀ u p` and `u₀` is divergence free, then `FracSolutionOn α T u p`
  for every `T`.

## Relations

`Breakdown.FracRestrictStatement` and `Breakdown.FracSolutionOn` are defined in
`NavierStokes.Unforced.Frac.StSpace`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of
`Breakdown.fracSpaceUnitBreakdown_of`.

## What stays open

Nothing: the statement is proved for every `α` and every `T`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

theorem fracRestrict : FracRestrictStatement := by
  intro α u₀ v q hv hdiv T
  have hsub : Icc (0 : ℝ) T ×ˢ (univ : Set Space) ⊆ Ici 0 ×ˢ univ :=
    prod_mono Icc_subset_Ici_self subset_rfl
  refine ⟨hv.smooth_velocity.mono hsub, hv.smooth_pressure.mono hsub, ?_, ?_⟩
  · intro t ht x
    have h := hv.momentum t ht.1 x
    rwa [one_smul] at h
  · intro t ht x
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · subst h0
      have hfun : v 0 = u₀ := funext hv.initial
      rw [hfun]
      exact hdiv x
    · exact hv.incompressible t hpos x

end Breakdown
