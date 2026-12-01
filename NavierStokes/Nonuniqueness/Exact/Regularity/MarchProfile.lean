/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Profile.MarchCandidate
public import NavierStokes.Nonuniqueness.Exact.Regularity.LevelProfile

/-!
# Propositions 1, 3 and 4 along the paper's route, for the candidate of March 2026

## Motivation

Propositions 3 and 4 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 10 and 13) speak about
"the solution `Ũ` in Proposition 1". Is there a candidate for which Proposition 1 is proved
the paper's way, so that the chain Proposition 1, Proposition 3, Proposition 4 runs with no
hypothesis left?

## The idea

For the candidate of March 2026, which the existing proof of this level certifies,
`Profile.exists_profilePerturbation_level` gives the perturbation `U` of Proposition 1 along the
paper's route (the weighted energy ball of Section 4.3), and `Profile.weakProfileResidual_march` is
the weak form of the first equation of Assumption 1. The candidate has the profile clauses of
Assumption 1 (`ApproximateSolution.Profile.of_candidate`). So Propositions 3 and 4 apply.

## Main results

* `exists_march_profile` (one example: the candidate of March 2026): there is `U ∈ H¹` with
  the conclusion of Proposition 1 such that `Ũ = smoothProfile Ū U` is smooth and
  `Ũ(ξ) = |ξ|⁻¹ A(ξ/|ξ|) + O(|ξ|⁻²)`.

## Relations

Uses `Profile.exists_profilePerturbation_level`, `contDiff_smoothProfile` and
`isLittleO_isBigO_smoothProfile_sub`. The profile of the existing proof, `levelProfile`, has the
same candidate and a correction from the existing route; `farFieldRate_levelProfile` is the rate for
it.

## What stays open

The eigenpair of Proposition 2 along the paper's route for this candidate. For the candidate of
November 2026 the profile and the eigenpair are those of `November.exists_profileEigenpair`
(`Exact/Candidates/Nonuniqueness.lean`), with no hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Asymptotics
open scoped ContDiff Topology Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- **Propositions 1, 3 and 4 for the candidate of March 2026, along the paper's route.**
There is a perturbation `U ∈ H¹(ℝ³)³` with the conclusion of Proposition 1 for the candidate
`Ū` of level 8, with `ε_U` and the constant `C = 2 (1 + 4.47) / 0.04251` of that proposition,
such that the exact profile `Ũ = smoothProfile Ū U` is smooth (Proposition 3) and has the far
field `Ũ(ξ) = |ξ|⁻¹ A(ξ/|ξ|) + O(|ξ|⁻²)` (Proposition 4). -/
theorem exists_march_profile :
    ∃ U : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)),
      ProfilePerturbation frozenCandidate.cartesianVelocity frozenStationaryResidual
        (Frozen.epsU : ℝ) (2 * (1 + (Frozen.mapNorm : ℝ)) / (Frozen.massCoercivity : ℝ)) U ∧
      ContDiff ℝ ∞ (smoothProfile frozenCandidate.cartesianVelocity U) ∧
      (fun ξ ↦ smoothProfile frozenCandidate.cartesianVelocity U ξ - ‖ξ‖⁻¹ • angularDatum ξ)
        =O[cocompact (ℝ^3)] fun ξ ↦ ‖ξ‖⁻¹ ^ 2 := by
  obtain ⟨U, hU⟩ := Profile.exists_profilePerturbation_level
  have hP := ApproximateSolution.Profile.of_candidate frozenCandidate frozenCandidate_scale_pos
  exact ⟨U, hU, (contDiff_smoothProfile hP hU Profile.weakProfileResidual_march).1,
    (isLittleO_isBigO_smoothProfile_sub hP hU Profile.weakProfileResidual_march).2⟩

end NavierStokes.Nonuniqueness.Exact
