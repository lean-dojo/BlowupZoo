/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Bundle
public import BoussinesqBlowup.Boundary.Interfaces.Statements

/-!
# The boundary blowup of 2D Boussinesq, conditional on numerical bounds: the statements

## Motivation

What exactly does the Lean proof of the blowup of the 2D Boussinesq equations in the half-plane
(Chen and Hou, Part I, Theorems 1, 3 and 4) assume, and what does it conclude? This module is the
answer in one place (question `bb-assumed` of the site): it states the three theorems as
propositions and proves nothing. A reader who wants to know what is claimed reads this module and
the definitions it names; `BoussinesqBlowup/Boundary/Outline.lean` proves the propositions.

## The idea

The proof of Chen and Hou has an analytic part (Part I) and a numerical part (Part II and
Part I, Appendix D). The analytic part shows that an energy of the perturbation of an approximate
self-similar profile stays below a threshold, provided finitely many families of inequalities
hold; the numerical part verifies these inequalities for one computed profile with a computer,
and proves with computed constants the velocity estimates that the analytic part uses (Part II,
Lemma 2.3). Here the analytic part is a theorem of Lean, and the inequalities and the velocity
estimates are hypotheses. So each statement below is an implication: for every profile, every
finite-rank data and all budgets that satisfy the hypotheses, the conclusion of the paper holds.

The hypotheses are four. The first two are qualitative, the third is the velocity estimate of
Part II, and the fourth is numerical:

* `P.Spec` (`FrozenProfile.Spec`): the profile `P = (ω̄, θ̄, ψ̄, φ̄^N, ᾱ₁)` has the symmetry of
  Part I, Section 2.1, is `C^{4,1}` up to the boundary, has the stream function of its vorticity,
  and decays at infinity with its derivatives up to order three at the rates of its far-field
  exponent. These are qualitative properties of a profile.
* `D.Spec P B` (`FiniteRankData.Spec`): the finite-rank data `D` (the velocity approximation and
  the approximate space-time solutions of the modes) are regular at the origin and have a
  separated representation, and the tables of the whole quadrant are the glued tables.
* `VelocityEstimates P D B`: the velocity remainder bounds of Part II, Lemma 2.3 for the
  velocity approximation of `D`, with tables of `B` as constants, and the two bounds of Part I
  that rest on it ((5.60)-(5.61) and the nonlocal terms of (5.102)). Each is a bound for every
  vorticity of a class. Part II proves them in its Section 4, with computed integrals of the
  kernels and the sharp Hölder estimates of Part I, Section 3. That proof is not formalized.
* `NumericalBounds P D B`: the inequalities. Each field is one family of Part I, Appendix D or of
  Part II; the docstring of a field gives its equation number and the printed value. They are
  of two kinds: inequalities between finitely many numbers (the scalar inequalities of
  Appendix D.1) and inequalities between tables at every point or pair of points (the final
  inequalities (D.4), (D.6), (D.10), (D.16) with their far-field forms). No field speaks of an
  arbitrary function.

The budgets `B` are the numbers and tables that the inequalities compare with the profile. The
theorems hold for every choice of them: a smaller stability rate or other tables give the same
conclusion as long as the inequalities hold.

## Main results (statements only)

* `StabilityFromBounds`: Part I, Theorem 3 from the hypotheses (all profiles, data and budgets).
* `FiniteRankStabilityFromBounds`: Part I, Theorem 4 from the hypotheses (all profiles, data and
  budgets).
* `BlowupFromBounds`: Part I, Theorem 1 from the hypotheses: finite-time blowup from smooth,
  compactly supported data (an existence statement, for all profiles, data and budgets that
  satisfy the hypotheses).

## Relations

`Boussinesq.BoundaryBlowup.stabilityFromBounds`, `finiteRankStabilityFromBounds` and
`blowupFromBounds` in `Outline.lean` prove the three propositions, from
`nonlinearStability_of_certificates`, `finiteRankStability_of_certificates` and
`finiteTimeBlowup_of_certificates`. The Euler statements of `EulerBlowup/Boundary/Statement.lean`
use the same four hypotheses and add the Euler bounds.

## What stays open

No instance of the hypotheses is proved in this library, and the proof of the velocity estimates
(Part II, Section 4, with the sharp Hölder estimates of Part I, Section 3) is not formalized. So
these are conditional theorems: Lean checks the implication, not the blowup itself.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- **Part I, Theorem 3, conditional on the numerical bounds**: for every profile `P` with `P.Spec`,
all finite-rank data `D` with `D.Spec P B` and all budgets `B` with the velocity estimates and the
numerical bounds, the profile is nonlinearly stable (`NonlinearStability P`): every admissible datum
with initial energy below `E_*` has a global solution of the normalized rescaled equations that
stays near the profile. -/
def StabilityFromBounds : Prop :=
  ∀ (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D),
    P.Spec → D.Spec P B → VelocityEstimates P D B → NumericalBounds P D B → NonlinearStability P

/-- **Part I, Theorem 4, conditional on the numerical bounds**: under the same hypotheses the
global solution also splits as `W = W₁ + Ŵ₂` with the finite-rank data `D`, and the energy
`E₄(W₁(t), W(t))` stays below `E_*` for all times (`FiniteRankStability P D`). -/
def FiniteRankStabilityFromBounds : Prop :=
  ∀ (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D),
    P.Spec → D.Spec P B → VelocityEstimates P D B → NumericalBounds P D B →
      FiniteRankStability P D

/-- **Part I, Theorem 1, conditional on the numerical bounds**: if some profile, finite-rank data
and budgets satisfy the four hypotheses, then there are smooth, compactly supported data with
the symmetry of Part I, Section 2.1 whose classical finite-energy solution of the 2D Boussinesq
equations in the half-plane has a vorticity that is unbounded as `t → T⁻` for a finite `T`
(`FiniteTimeBlowup`). -/
def BlowupFromBounds : Prop :=
  ∀ (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D),
    P.Spec → D.Spec P B → VelocityEstimates P D B → NumericalBounds P D B → FiniteTimeBlowup

end Boussinesq.BoundaryBlowup
