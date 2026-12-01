/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.ProfileEigenpair
public import NavierStokes.Nonuniqueness.Exact.Statement.CandidateProfile
public import NavierStokes.Nonuniqueness.Exact.Statement.UnstableProfileInstance
import NavierStokes.Nonuniqueness.Profile.FarField
import NavierStokes.Nonuniqueness.Profile.Smoothness
import NavierStokes.Nonuniqueness.Profile.SobolevRegularity
import NavierStokes.Nonuniqueness.Profile.WeakDivergence

/-!
# Theorem 2 and the far-field rate (1.13) for the profile of the existing proof

## Motivation

Propositions 3 and 4 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 10 and 13) are proved in
`Exact/Regularity` for every `Ū` with the profile clauses of Assumption 1. Is there such a `Ū`?
And does the profile that the existing proof of this level constructs have the rate (1.13),
`Ũ(ξ) = |ξ|⁻¹ A(ξ/|ξ|) + O(|ξ|⁻²)`? The existing proof has no rate.

## The idea

Every coefficient array of the level's own representation of a candidate, with a positive
scale, has the profile clauses of Assumption 1: the candidate is smooth away from the origin,
locally Lipschitz, divergence-free in distributions, and differs from `|ξ|⁻¹ A` by a field with
symbol decay of order `-3`. These are lemmas of the existing proof, collected in
`ApproximateSolution.Profile.of_candidate`.

The smooth exact profile of the existing proof is, by definition, the continuous member of the
class of `Ū + U` for the frozen candidate `Ū` and the exact correction `U`. That is
`smoothProfile Ū U`. So Proposition 4 applies to it.

## Main results

* `smoothExactProfile_eq_smoothProfile` (one example): the smooth exact profile of level 8 is
  `smoothProfile` of the frozen candidate and the exact correction.
* `farFieldRate_levelProfile` (one example: the profile of level 8): (1.13).
* `isLittleO_levelProfile_sub`: (1.7) for the same profile.
* `exists_profileEigenpair_level` (one example): Theorem 2 as printed, with `ṽ ≠ 0`, for the smooth
  exact profile of level 8, an eigenpair of the existing proof and the datum of its candidate.

## Relations

Uses `ApproximateSolution.Profile.of_candidate`, `isBigO_smoothProfile_sub` (Proposition 4 in the
form that takes a divergence-free correction and the weak equation), `ProfileEigenpair.of_weak`,
`exactProfile_spec_of_exists` and
`nonuniquenessCertificates` of level 8. `UnstableProfile.FarFieldRate` is the hypothesis of the one
step of Section 2.2 that cites (1.13). The exact correction and the eigenpair come from the
existing proof, not from the paper's proofs of Propositions 1 and 2; smoothness and the far
field are Propositions 3 and 4 of this folder.

## What stays open

Nothing for the data of November 2026: the same statement is `November.exists_profileEigenpair`
(`Exact/Candidates/Nonuniqueness.lean`), with no hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Asymptotics
open PDE.Analysis NavierStokes.SpectralProfile
open scoped ContDiff Topology Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- The smooth exact profile of the existing proof is `smoothProfile Ū U` for the frozen
candidate `Ū` and the exact correction `U`. -/
theorem smoothExactProfile_eq_smoothProfile :
    smoothExactProfile = smoothProfile frozenCandidate.cartesianVelocity exactCorrection :=
  rfl

/-- **The far-field rate (1.13) for the profile of level 8** (Theorem 2, clause 2, p. 4):
`Ũ(ξ) = |ξ|⁻¹ A(ξ/|ξ|) + O(|ξ|⁻²)` for the smooth exact profile of the existing proof and the
angular datum of its candidate. This is Proposition 4 for the frozen candidate and the exact
correction. -/
theorem farFieldRate_levelProfile : levelProfile.FarFieldRate := by
  obtain ⟨hdiv, -, -, hweak, -⟩ :=
    exactProfile_spec_of_exists nonuniquenessCertificates.exists_isExactCorrectionSplit
  exact isBigO_smoothProfile_sub
    (ApproximateSolution.Profile.of_candidate frozenCandidate frozenCandidate_scale_pos) hdiv hweak

/-- **The boundary condition (1.7) for the profile of level 8** (p. 3):
`Ũ(ξ) = |ξ|⁻¹ A(ξ/|ξ|) + o(|ξ|⁻¹)`. -/
theorem isLittleO_levelProfile_sub :
    (fun ξ ↦ levelProfile.U ξ - ‖ξ‖⁻¹ • levelProfile.A ξ) =o[cocompact (ℝ^3)]
      fun ξ ↦ ‖ξ‖⁻¹ :=
  farFieldRate_levelProfile.trans_isLittleO isLittleO_inv_norm_sq_inv_norm

/-- **Theorem 2 of Hou, Wang and Yang for the profile of level 8** (arXiv:2509.25116v3, p. 4),
with `ṽ ≠ 0`: the smooth exact profile of the existing proof, an unstable eigenpair of its
linearization and the angular datum of its candidate form a weak solution of (1.12) with
`Ũ ∈ H¹_loc` and `ṽ ∈ H¹`; `Ũ` is smooth; and `Ũ` has the far field (1.13) with a datum that
satisfies (1.8). So the conclusion of Theorem 2 has an instance. -/
theorem exists_profileEigenpair_level :
    ∃ (vt : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))) (lam : ℝ),
      ProfileEigenpair smoothExactProfile vt lam angularDatum ∧ vt ≠ 0 := by
  have hsplit := nonuniquenessCertificates.exists_isExactCorrectionSplit
  obtain ⟨hdiv, -, -, hweak, -⟩ := exactProfile_spec_of_exists hsplit
  obtain ⟨μ, hμ, v, hv, hdv, -, heig⟩ := nonuniquenessCertificates.exists_unstable_eigen hsplit
  exact ⟨v, -μ, ProfileEigenpair.of_weak
    (ApproximateSolution.Profile.of_candidate frozenCandidate frozenCandidate_scale_pos) hdiv hweak
        hμ hdv
    heig, hv⟩

end NavierStokes.Nonuniqueness.Exact
