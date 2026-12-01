/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.CutoffHs
public import NavierStokes.Unforced.Uniqueness.SimpleTerms
public import NavierStokes.Unforced.Uniqueness.CubicTerm
public import NavierStokes.Unforced.Uniqueness.MixedStress
public import NavierStokes.Unforced.Uniqueness.SelfStress
public import NavierStokes.Unforced.Uniqueness.DifferenceEstimateAux

/-!
# The bound of the right side of the local energy identity for a difference of solutions

The local energy of the difference of two smooth solutions has a time derivative with many terms,
and uniqueness needs one bound for it: a multiple of the energy plus an error of size `1/r`.
`Breakdown.differenceRHS_le` gives it: there is `K` with `differenceRHS r u w ≤ 2 U₁ cutoffEnergy r
w + K (1 + U₀) (A² + A⁶) / r` for all `r ≥ 1` and all data with `IsDifferenceData A U₀ U₁ u w`.
`Breakdown.eq_of_isSolutionOn` in `NavierStokes.Unforced.Uniqueness.SmoothUniqueness` uses it in an
argument of Gronwall type.

## Motivation

The local energy of the difference of two smooth solutions has a time derivative with many
terms. Uniqueness needs one inequality: the derivative is at most a multiple of the energy
plus an error of size `1/r` (question `unforced`). This module states that inequality
without hypotheses, for the chain `space`.

## The idea

The terms are the dissipation, a term with the Laplacian of the cutoff, the transport by the
first solution, the cubic term, the stretching by the gradient of the first solution, and
three pressure terms. Each has a bound in another module. The stretching term is at most
`2 U₁` times the local energy, where `U₁` bounds the gradient of the first solution. All
other terms carry a factor `1/r` or are absorbed by the dissipation, with the help of the
Sobolev bound of the cut-off field. This module applies the lemma that combines the bounds.

## Main results

* **all** `Breakdown.differenceRHS_le`: there is `K` such that for all smooth divergence-free
  `u` with `|u| ≤ U₀` and `|∇u| ≤ U₁`, all smooth divergence-free `w` with `∫ |w|² ≤ A²` and
  all `r ≥ 1`, `differenceRHS r u w ≤ 2 U₁ cutoffEnergy r w + K (1 + U₀) (A² + A⁶) / r`.

## Relations

The theorem is `Breakdown.differenceRHS_le_of_bounds` of
`NavierStokes.Unforced.Uniqueness.DifferenceEstimateAux` applied to
`Breakdown.cutoffSixthNorm_le`, `Breakdown.sumSecondPartials_term_le`,
`Breakdown.transport_term_le`, `Breakdown.stretching_term_le`, `Breakdown.cubic_term_le`,
`Breakdown.mixed_stress_le` and `Breakdown.self_stress_le`. `Breakdown.eq_of_isSolutionOn` of
`NavierStokes.Unforced.Uniqueness.SmoothUniqueness` uses it in an argument of Gronwall type.

## What stays open

Nothing: the inequality holds for all data of the class `Breakdown.IsDifferenceData`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- The right side of the local energy identity is at most `2 U₁` times the energy plus `O(1/r)`. In
full: there is `K` such that for all smooth divergence-free `u` with `|u| ≤ U₀` and `|∇u| ≤ U₁`, all
smooth divergence-free `w` with `∫ |w|² ≤ A²` and all `r ≥ 1`, `differenceRHS r u w ≤ 2 U₁
cutoffEnergy r w + K (1 + U₀) (A² + A⁶) / r`. The proof is `Breakdown.differenceRHS_le_of_bounds`
applied to the bounds of the single terms, `Breakdown.cutoffSixthNorm_le`,
`Breakdown.sumSecondPartials_term_le`, `Breakdown.transport_term_le`,
`Breakdown.stretching_term_le`, `Breakdown.cubic_term_le`, `Breakdown.mixed_stress_le` and
`Breakdown.self_stress_le`. -/
theorem differenceRHS_le : ∃ K : ℝ, ∀ (A U₀ U₁ : ℝ) (u w : Space → Space),
    IsDifferenceData A U₀ U₁ u w → ∀ r : ℝ, 1 ≤ r →
      differenceRHS r u w ≤ 2 * U₁ * cutoffEnergy r w + K * (1 + U₀) * (A ^ 2 + A ^ 6) / r :=
  differenceRHS_le_of_bounds cutoffSixthNorm_le sumSecondPartials_term_le transport_term_le
    stretching_term_le cubic_term_le mixed_stress_le self_stress_le

end Breakdown
