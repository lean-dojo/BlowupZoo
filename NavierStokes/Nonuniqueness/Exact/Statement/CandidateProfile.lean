/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Statement.ApproximateSolution
public import NavierStokes.Nonuniqueness.Profile.FarField
import NavierStokes.Nonuniqueness.Profile.Smoothness
import NavierStokes.Nonuniqueness.Profile.SobolevRegularity
import NavierStokes.Nonuniqueness.Profile.WeakDivergence

/-!
# The profile clauses of Assumption 1 for every candidate of level 8's layout

## Motivation

`ApproximateSolution.Profile` lists what Section 2.1 of Hou, Wang and Yang (arXiv:2509.25116v3, p.
10) uses of the approximate profile `Ū`: smooth away from the origin, `H¹_loc`, divergence free, and
the far field (1.14), (1.15). Does any field have these clauses? Both candidates of this level
are coefficient arrays of one layout, the one of March 2026 in the existing proof and the one of
November 2026 in `Exact/Candidates/`. Is one theorem enough for both?

## The idea

Yes. The existing proof has each clause as a lemma about every coefficient array
`CandidateCoefficients M L`, for all numbers of modes. The far field needs a positive scale. The
theorem below puts the lemmas into the structure.

## Main results

* `ApproximateSolution.Profile.of_candidate` (scope: the **family** of all coefficient arrays with a
  positive scale, all numbers of modes): the profile clauses of Assumption 1, with the angular
  datum of the array.

## Relations

Uses level 8's `CandidateCoefficients.contDiffAt_cartesianVelocity`,
`isLocallyWkpOn_cartesianVelocity_component`, `distributionallyDivergenceFree_cartesianVelocity`,
`angularDatum_smul`, `contDiffAt_angularDatum` and
`hasSymbolDecay_cartesianVelocity_sub_farField`. Used by `November.profile_Ubar`
(`Exact/Candidates/ApproximateSolution.lean`) for the profile of November 2026 and by
`exists_profileEigenpair_level`, `farFieldRate_levelProfile` (`Exact/Regularity/LevelProfile.lean`)
and `exists_march_profile` (`Exact/Regularity/MarchProfile.lean`) for the candidate of March 2026.
So `ApproximateSolution.Profile` has instances.

## What stays open

Nothing here. The other clauses of Assumption 1 (the two equations with their pressures and
residuals, `H²_loc`, and the clauses on `v̄`) are in `Exact/Candidates/ApproximateSolution.lean` for
the November data.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

open MeasureTheory SpectralProfile
open scoped ContDiff

/-- **The clauses of Assumption 1 on `Ū` hold for every coefficient array**: the Cartesian
velocity of a `CandidateCoefficients` with a positive scale is smooth away from the origin, in
`H¹_loc`, divergence free in the sense of distributions, and has the far field
`|ξ|⁻¹ A(ξ/|ξ|)` of (1.14) and (1.15) with `A` its angular datum, which is homogeneous of degree
zero and smooth away from the origin. Each clause is a theorem of level 8. -/
theorem ApproximateSolution.Profile.of_candidate {M L : ℕ} (B : CandidateCoefficients M L)
    (hscale : 0 < B.scale) : ApproximateSolution.Profile B.cartesianVelocity B.angularDatum where
  contDiffOn _ hx := (B.contDiffAt_cartesianVelocity hx).contDiffWithinAt
  locallyH1 i := B.isLocallyWkpOn_cartesianVelocity_component 2 i
  divergenceFree := B.distributionallyDivergenceFree_cartesianVelocity
  A_homogeneous x _ hc := B.angularDatum_smul x hc
  A_contDiffAt _ hx := B.contDiffAt_angularDatum hx
  farField := B.hasSymbolDecay_cartesianVelocity_sub_farField hscale

end NavierStokes.Nonuniqueness.Exact
