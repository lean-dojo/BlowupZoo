/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Bundle
public import BoussinesqBlowup.Boundary.Interfaces.Statements

/-!
# Conditional theorems for the inviscid, unforced 2D Boussinesq equations in the upper half-plane

## Motivation

Theorems 1, 3 and 4 concern data with vorticity odd and temperature even under horizontal
reflection. This module states their hypotheses and conclusions; `Outline.lean` proves the
implications. They do not exhibit a profile satisfying the hypotheses.

## The idea

The proof of Chen and Hou has an analytic part (Part I) and a numerical part (Part II and
Part I, Appendix D). The analytic part shows that an energy of the perturbation of an approximate
self-similar profile stays below a threshold, provided finitely many families of inequalities
hold. Here the velocity estimates of Part II, Lemma 2.3 and the numerical bounds are hypotheses.
The latter draw on the authors' code checks, stored tables and technical conditions. Eleven
comparisons of physical quantities with computed margins remain open. For every profile, every
finite-rank data and all budgets that satisfy the hypotheses, the conclusion of the paper holds.

The hypotheses are four. The first two are qualitative, the third is the velocity estimate of
Part II, and the fourth is numerical:

* `P.Spec` (`FrozenProfile.Spec`): the profile `P = (ω̄, θ̄, ψ̄, φ̄^N, ᾱ₁)` has the symmetry of
  Part I, Section 2.1; `ω̄`, `θ̄` and `φ̄^N` are `C^{4,1}` up to the boundary and `ψ̄`, the stream
  function of `ω̄`, is `C⁴`; the derivatives up to order three obey the bounds (Decay), which
  for `θ̄` and `φ̄^N` allow growth. These are qualitative properties of a profile.
* `D.Spec P B` (`FiniteRankData.Spec`): the finite-rank data `D` (the velocity approximation and
  the approximate space-time solutions of the modes) are regular at the origin and have a
  separated representation, and the tables of the whole quadrant are the glued tables.
* `VelocityEstimates P D B`: the velocity remainder bounds of Part II, Lemma 2.3 for the
  velocity approximation of `D`, with tables of `B` as constants. Each is a bound for every
  vorticity of a class. The bounds of Part I that rest on it, (5.60)-(5.61) and the nonlocal
  terms of (D.2), are proved from it (`Certificates.velocityRemainder`). Part II proves the
  lemma in its Section 4, with computed integrals of the kernels and the sharp Hölder estimates of
  Part I, Section 3. The local strain identities are proved; the full operator bound is not.
* `NumericalBounds P D B`: the inequalities. Each field is one family of Part I, Appendix D or of
  Part II; the docstring of a field gives its equation number and the printed value where the
  paper prints them, and says so where it does not. Most are of two kinds: inequalities between
  finitely many numbers (the scalar inequalities of Appendix D.1) and inequalities between tables
  at every point or pair of points (the final inequalities (D.4), (D.6), (D.10), (D.16) with their
  far-field forms); a few bound integrals of fixed tables by numbers (the strain budgets of
  Appendix D.1.3). For (D.18) the input is a strict order-zero bound on integrals of the fixed
  modes. The positive lower bound on rescaled vorticity used in Theorem 1 is a conclusion, not
  a numerical input: near the origin the profile has nonzero slope along the interior diagonal
  and the perturbation is uniformly quadratic (`IsFiniteRankSplit.hasVorticityFloor`).

The budgets `B` are the numbers and tables that the inequalities compare with the profile. The
theorems hold for every choice of them: a smaller stability rate or other tables give the same
conclusion as long as the inequalities hold.

Here `B` is the effective budget `raw.forStoppedProfile P`: the structural equality, the velocity
estimates and the regional numerical checks all use the same residual charges, fixed velocity
and full quotient.
`Budgets.forStoppedProfile_eq` recovers every previously paid budget.

## Main results (statements only)

* `StabilityFromBounds`: Part I, Theorem 3 from the hypotheses (all profiles, data and budgets),
  with its last sentence, the blowup of smooth data, in the form of Theorem 1 (`StableBlowup P`),
  which gives the printed existence of one such datum (`FiniteTimeBlowup`).
* `FiniteRankStabilityFromBounds`: Part I, Theorem 4 from the hypotheses (all profiles, data and
  budgets), with the same last sentence.
* `BlowupFromBounds`: Part I, Theorem 1 from the hypotheses, on the compactly supported data of
  the proof ((4.47)) and with the energy `E₃` of (5.59) for the weighted `C^{1/2}` norm that the
  theorem does not name: for some `δ > 0` the smooth, compactly supported symmetric data within
  `δ` of the profile in `E₃` form a nonempty family, and the solution from every one of them, the
  only one of the class of the half-plane uniqueness theorem, blows up in finite time and is
  nearly self-similar (all profiles, data and budgets). For the existence of data the compact
  support asks more than the print, for the stability it covers fewer data.

The energies `E₃`, `E₄` and `E_in` are those of the papers, with the Hölder weight
`ψ₁ = |x|⁻² + 0.5 |x|^{-1/2} + 0.2 |x|^{-1/6}` of (C.1a) and (5.9) (`Interfaces/Parameters.lean`).

## Relations

`Boussinesq.BoundaryBlowup.stabilityFromBounds`, `finiteRankStabilityFromBounds` and
`blowupFromBounds` in `Outline.lean` prove the three propositions, from
`nonlinearStability_of_certificates`, `finiteRankStability_of_certificates` and
`stableBlowup_of_certificates`; the last goes through `StableBlowupInEnergy P`, Theorem 1 with
the closeness `E_in < E_*` of Theorem 4, and the comparison of `E₃` and `E_in` on smooth data
(`Blowup/InitialEnergyNorm.lean`). The existence-only form `FiniteTimeBlowup`, the last sentence
of Theorems 3 and 4, follows from `StableBlowup P` by `StableBlowup.finiteTimeBlowup`. The
stability claims `NonlinearStability P` and `FiniteRankStability P D` are the first conjuncts and
follow alone by `.1`. The Euler statements of
`EulerBlowup/Boundary/Statement.lean` use the same four hypotheses and add the Euler bounds.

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
with initial energy `E_in < E_*`, the smallness of Theorem 4 that realizes the printed "sufficiently
close in `E_in`", has a global solution of the normalized rescaled equations, the only one of its
class, that stays near the profile. Consequently, the last sentence of the theorem, smooth
compactly supported data with finite energy can be chosen whose solution of the physical equations
blows up in finite time, in the form of Theorem 1 (`StableBlowup P`): for some `δ > 0` the smooth,
compactly supported symmetric data within `δ` of the profile in `E₃` form a nonempty family, and
the solution from every one of them blows up in finite time and stays near the profile. The
print's sentence says only that such data exist (`FiniteTimeBlowup`), which follows
(`StableBlowup.finiteTimeBlowup`). -/
def StabilityFromBounds : Prop :=
  ∀ (P : FrozenProfile) (D : FiniteRankData) (raw : Budgets D),
    let B := raw.forStoppedProfile P
    P.Spec → D.Spec P B → VelocityEstimates P D B → NumericalBounds P D B →
      NonlinearStability P ∧ StableBlowup P

/-- **Part I, Theorem 4, conditional on the numerical bounds**: under the same hypotheses the
global solution, the only one of its class, also splits as `W = W₁ + Ŵ₂` with the finite-rank data
`D`, the split is unique on `[0, ∞)`, and the energy `E₄(W₁(t), W(t))` stays below `E_*` for all
times (`FiniteRankStability P D`); and its last sentence, the same as that of Theorem 3, in the
form of Theorem 1 (`StableBlowup P`), from which the existence of smooth compactly supported data
whose physical solution blows up in finite time, the sentence as printed, follows
(`FiniteTimeBlowup`). -/
def FiniteRankStabilityFromBounds : Prop :=
  ∀ (P : FrozenProfile) (D : FiniteRankData) (raw : Budgets D),
    let B := raw.forStoppedProfile P
    P.Spec → D.Spec P B → VelocityEstimates P D B → NumericalBounds P D B →
      FiniteRankStability P D ∧ StableBlowup P

/-- **Part I, Theorem 1, conditional on the numerical bounds**: under the same hypotheses there is
`δ > 0` such that the smooth, compactly supported data with vorticity odd and temperature even
in the horizontal coordinate (Part I, Section 2.1),
within `δ` of the profile in the weighted `C^{1/2}` norm `E₃` of (5.59),
`E₃(ω₀ - ω̄, θ₀ₓ - θ̄ₓ, θ₀ᵧ - θ̄ᵧ) < δ`, form a nonempty family. From each such datum the
inviscid, unforced 2D Boussinesq equations in the upper half-plane have a classical solution with
finite energy on `[0, T)` for a finite `T`, with vorticity and temperature smooth on the closed
half-plane at every time of `[0, T)`. It has the Green stream function and supports bounded on
compact intervals of times, and is the only solution of that class from the datum; its
vorticity is unbounded as `t → T⁻`, and after the dynamic rescaling it stays near the profile,
with the bounds of Theorem 3, up to `T` (`StableBlowup P`). -/
def BlowupFromBounds : Prop :=
  ∀ (P : FrozenProfile) (D : FiniteRankData) (raw : Budgets D),
    let B := raw.forStoppedProfile P
    P.Spec → D.Spec P B → VelocityEstimates P D B → NumericalBounds P D B → StableBlowup P

end Boussinesq.BoundaryBlowup
