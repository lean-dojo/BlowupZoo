/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Correction.FrozenCoefficients
public import NavierStokes.Nonuniqueness.Eigenvalue.Capture
public import NavierStokes.Nonuniqueness.Profile.CompensationMultiplier
public import NavierStokes.Nonuniqueness.Exact.Candidates.ClassicalFields
public import Upstream.PDEAtlas.Spaces.Sobolev.Calculus.LipschitzCoefficient

/-!
# The coefficients of level 8 are cases of the general ones

## Motivation

Level 8 builds the coefficients of its weak forms for one profile, the frozen candidate of
March 2026, and for its compensation: the profile in `W^{1,∞}` of a bounded open set, the
profile in `L^∞(ℝ³)`, and the entries of the compensation in `L^∞`. The paper-exact library
builds the same objects for every locally Lipschitz field, for every profile of level 8's
layout and for every bounded matrix field. Are the objects of level 8 the general ones at its
data?

## The idea

Yes, by definition. Each pair is built by the same construction from the same function, so
the two sides are equal by unfolding. Level 8 is not edited, so its definitions stay, and these
equalities record the relation.

## Main results

* `frozenVelocityCoefficient_eq_lipschitzCoefficient` (scope: all bounded open sets of `ℝ³`, one
  field, the frozen candidate): level 8's coefficient is `SobolevSpace.lipschitzCoefficient` of
  the frozen candidate.
* `Eigenvalue.frozenLinfty_eq_cartesianVelocityTop` (one field): level 8's `L^∞` coefficient is
  `CandidateCoefficients.cartesianVelocityTop` of the frozen candidate.
* `CompensationCoefficients.cartesianMultiplier_eq_operatorEntry` (all compensation arrays, all
  subsets of `ℝ³`): level 8's multiplier is `SobolevSpace.operatorEntry` of the Cartesian
  operator of the compensation.

## Relations

The general objects are in `Upstream/PDEAtlas/Spaces/Sobolev/Calculus/LipschitzCoefficient.lean`
(staged) and `Candidates/ClassicalFields.lean`. Level 8's are in
`Correction/FrozenCoefficients.lean`, `Eigenvalue/Capture.lean` and
`Profile/CompensationMultiplier.lean`. With these equalities every lemma on the general
objects applies to level 8's.

## What stays open

Level 8's lemmas on its objects (`frozenVelocityCoefficient_rows`,
`sum_frozenVelocityCoefficient_deriv`, `ae_frozenVelocityCoefficient_compensation`,
`frozenLinfty_ae`, `cartesianMultiplier_ae`, `Eigenvalue.frozenCandidate_classical`) keep their
own proofs: they are the general lemmas at these data, and level 8 is not edited.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE NavierStokes.SpectralProfile
open scoped ENNReal RealInnerProductSpace Sobolev

namespace NavierStokes.Nonuniqueness

/-- **Level 8's `W^{1,∞}` coefficient of its frozen candidate is the general one**: on every
bounded open set, `frozenVelocityCoefficient` is `SobolevSpace.lipschitzCoefficient` of the
frozen candidate. The two are chosen from the same existence statement. -/
theorem frozenVelocityCoefficient_eq_lipschitzCoefficient {Ω : Set (ℝ^3)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (i : Fin 3) :
    frozenVelocityCoefficient hΩ hb i =
      SobolevSpace.lipschitzCoefficient frozenCandidate.locallyLipschitz_cartesianVelocity
        hΩ hb i :=
  rfl

/-- **Level 8's `L^∞` coefficient of its frozen candidate is the general one**:
`Eigenvalue.frozenLinfty` is `CandidateCoefficients.cartesianVelocityTop` of the frozen
candidate. Both are the class of the same component. -/
theorem Eigenvalue.frozenLinfty_eq_cartesianVelocityTop (i : Fin 3) :
    Eigenvalue.frozenLinfty i = frozenCandidate.cartesianVelocityTop i :=
  rfl

end NavierStokes.Nonuniqueness

namespace NavierStokes.SpectralProfile

/-- **Level 8's compensation multiplier is the general entry of a matrix field**: for every
compensation array and every subset `Ω` of `ℝ³`, `cartesianMultiplier Ω i j` is
`SobolevSpace.operatorEntry` of the Cartesian operator of the compensation, for any proof that
the operator is essentially bounded on `Ω`. Both are the class of `x ↦ (Q(x) e_j)_i`. -/
theorem CompensationCoefficients.cartesianMultiplier_eq_operatorEntry {M L : ℕ}
    (Q : CompensationCoefficients M L) (Ω : Set (ℝ^3))
    (hT : MemLp Q.cartesianOperator ∞ (domainMeasure 3 Ω)) (i j : Fin 3) :
    Q.cartesianMultiplier Ω i j = SobolevSpace.operatorEntry Q.cartesianOperator hT i j :=
  rfl

end NavierStokes.SpectralProfile
