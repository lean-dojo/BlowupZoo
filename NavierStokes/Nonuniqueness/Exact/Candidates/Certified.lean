/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.ApproximateSolution
public import NavierStokes.Nonuniqueness.Exact.Candidates.ProfilePerturbation
public import NavierStokes.Nonuniqueness.Exact.Candidates.EigenpairPerturbation
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Energy
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Final

/-!
# Assumption 1 and Propositions 1, 2 for the November data, with (4.65) and (4.85) certified

## Motivation

This module applies two of the certificates of Section 4.5.1 of arXiv:2509.25116v3 for the
November data: that of the residual of the profile (4.65) and that of the interaction
aggregate (4.85). With these two alone, what is left of Assumption 1 (pp. 5-6), and what is
left of the hypotheses of Propositions 1 and 2 (p. 6)?

## The idea

For Assumption 1, one bound. The residual of the profile is certified by the exact rule
(`Residual.profile_residual_le`). The two numbers of the eigenpair follow from a bound of the raw
residual of the eigenpair, and every other clause is proved. So Assumption 1 holds for the November
data as soon as the raw residual of the eigenpair is at most `ε_v` in `L²`. The certificate of that
bound is the family `ExactCert/EigenResidual`, which imports this module; its last module
proves the bound with no hypothesis.

For Proposition 1, nine printed statements. `November.exists_profilePerturbation_of_inputs` derives
the proposition from eleven statements of Section 4.5.1. Two of them are the theorems
`Residual.profile_residual_le` and `Interaction.aggregate_le`. The other nine are hypotheses here.

For Propositions 1 and 2 together, the bound of the raw residual and nineteen statements.
`November.propositions_of_printed` derives them from the 22 statements (4.65) to (4.72),
(4.74) to (4.87) and from the bound of `Θ_s`. Of these, (4.65) and (4.85) are theorems, and
(4.66), (4.67) follow from the bound of the raw residual. The other eighteen statements and
the bound of `Θ_s` are hypotheses here.

Other certificate families prove some of these hypotheses. They are applied in
`Candidates/CertifiedBounds.lean`, which imports every family that proves a display and has the list
of what is left; this module imports two, because the family of the raw residual imports it.

## Main results

All of them are about one example, the November data.

* `November.approximateSolution_of_raw`: Assumption 1 for the November tuple from
  `November.RawResidualBound` alone.
* `November.exists_profilePerturbation_of_ballBounds` (all data of Section 4.3 over the November
  profile): Proposition 1 from the bounds on the balls and (4.79), with no hypothesis on the
  residual.
* `November.exists_profilePerturbation_of_remaining`: Proposition 1 for the November profile, with
  `C = 2 (1 + 4.29) / a^U`, from the statements (4.70), (4.71), (4.72), (4.74), (4.76), (4.77),
  (4.79), (4.84) and (4.86). Every other hypothesis is proved.
* `November.propositions_of_remaining`: Propositions 1 and 2 together, from the bound of the
  raw residual of the eigenpair, the statements of Section 4.5.1 other than (4.65), (4.66),
  (4.67), (4.73) and (4.85), and the bound of `Θ_s`.
* `November.exists_unstable_of_remaining`: from the same hypotheses, the linearization at
  `Ũ = Ū + U` has a weak eigenvalue `μ = -λ̃ > 0.096` with a nonzero divergence-free
  eigenfunction in `H¹(ℝ³)³`.

## Relations

They are `November.approximateSolution_of_bounds` (`Candidates/ApproximateSolution.lean`),
`November.exists_profilePerturbation_of_bounds` and `November.exists_profilePerturbation_of_inputs`
(`Candidates/ProfilePerturbation.lean`), `November.propositions_of_printed` and
`November.exists_unstable_of_printed` (`Candidates/EigenpairPerturbation.lean`) with
`Residual.profile_residual_le` (`ExactCert/Residual/Energy.lean`) and `Interaction.aggregate_le`
(`ExactCert/Interaction/Final.lean`). The numbers (4.66) and (4.67) are
`November.eigenpair_residual_le_of_raw` and `eigenvalue_le_of_raw`. In this folder only this module
and `Candidates/CertifiedBounds.lean` import the two certificates, so that the other modules do not
wait for their row checks. `EigenResidual.rawResidualBound_of_rowChecks`
(`ExactCert/EigenResidual/Final.lean`) proves `RawResidualBound` from the 2009 row checks of
the eigenpair. The kernel has run them, so `EigenResidual.rawResidualBound`
(`ExactCert/EigenResidual/Bound.lean`) has no hypothesis, `EigenResidual.approximateSolution` there
applies `approximateSolution_of_raw` to it, and `EigenResidual.eigenpair_residual_le` to
`norm_grad_vbar_le` are the four numbers of the eigenpair.

## What stays open

`November.RawResidualBound`, that is `‖E_raw‖_{L²} ≤ 4.81·10⁻⁶` for the residual of the
normalized eigenpair at the raw eigenvalue, is a hypothesis here. It is a theorem of the family
`ExactCert/EigenResidual` (`EigenResidual.rawResidualBound`), which imports this module, so it
is applied in `Candidates/CertifiedBounds.lean` and not here; the same holds for (4.68) and (4.69).
The theorems of this module take as hypotheses,
for Proposition 1, the nine statements (4.70), (4.71), (4.72), (4.74), (4.76), (4.77), (4.79),
(4.84) and (4.86), and for Proposition 2, in addition, (4.68), (4.69), (4.75), (4.78), (4.80),
(4.81), (4.82), (4.83), (4.87) and the bound of `Θ_s`. Which of them are theorems is recorded
in `Candidates/CertifiedBounds.lean` (`NumericalBounds.of_remaining`, `exists_profilePerturbation`).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry PDE
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Matrix

namespace NavierStokes.Nonuniqueness.Exact.November

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-- **Assumption 1 for the November data, from one bound.** With the certificate of (4.65), the
tuple `(Ū, P̄, v̄, q̄, λ̄)` of the November data satisfies Assumption 1 of arXiv:2509.25116v3
(pp. 5-6) with `ε_U = 4.97·10⁻⁶` and `ε_v = 4.81·10⁻⁶` as soon as the raw residual of the
eigenpair is at most `ε_v` in `L²`. -/
theorem approximateSolution_of_raw (hraw : RawResidualBound) :
    ApproximateSolution Ubar Pbar vbar qbar lambdaBar profile.stationaryResidual
      (eigenResidual vbar qbar lambdaBar) epsU epsV datum :=
  approximateSolution_of_bounds Residual.profile_residual_le hraw

/-- **Proposition 1 (p. 6) for the November profile, with the certificate of (4.65).** For data
`P` of Section 4.3 over the November profile and inputs `s` within the printed bounds with
`0 ≤ G`, `0 ≤ I`, the bounds (4.23), (4.84), (4.86), (4.85) on the balls and the bound (4.79)
of `G^U` in `L²(ℝ³)` give a divergence-free `U ∈ H¹(ℝ³)³` that satisfies (1.16), with
`‖U‖_{L²} ≤ 2 (1 + Θ_φ) / a^U · ε_U`. No hypothesis on the residual `E^U` is left: its bound is
`Residual.profile_residual_le`. -/
theorem exists_profilePerturbation_of_ballBounds {F : Type*} [Fintype F] {ρ₀ : ℝ}
    (P : Profile.BallProblems F Ubar profile.stationaryResidual ρ₀)
    {s : ProfileInputs} (hs : s.Certified) (hG : 0 ≤ s.G) (hI : 0 ≤ s.I)
    (h423 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ,
      (1 / 4 - eta1 - s.M2) *
          ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        (1 - s.M1) *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
            P.profileForm ρ u u)
    (h484 : ∀ ρ, ρ₀ ≤ ρ → ∀ c : F → ℝ,
      c ⬝ᵥ (Matrix.gram ℝ (P.qB ρ)) *ᵥ c ≤ s.ΘQ * ∑ j, c j ^ 2)
    (h486 : ∀ ρ, ρ₀ ≤ ρ →
      ∑ j, ‖ContinuousLinearMap.l2MatrixTransport (P.gradTop ρ j)‖ ^ 2 ≤ s.G ^ 2)
    (h485 : ∀ ρ, ρ₀ ≤ ρ → ∑ i, ∑ j,
      ‖ContinuousLinearMap.l2MatrixTransport (P.gradTop ρ j) (P.φB ρ i)‖ ^ 2 ≤ s.I ^ 2)
    (h479 : ∀ w : H, ‖Stationary.massCLM (P.G w)‖ ≤ s.Θφ * ‖Stationary.massCLM w‖) :
    ∃ U : H, ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + s.Θφ) / aU) U :=
  exists_profilePerturbation_of_bounds P hs hG hI Residual.profile_residual_le h423 h484 h486 h485
      h479

/-- **Proposition 1 (p. 6) for the November profile, from nine statements of Section 4.5.1,
with (4.65) and (4.85) certified.** Assume (4.70), (4.71), (4.72), (4.74), (4.76), (4.77), (4.79),
(4.84) and (4.86) for the November data. Then there is a divergence-free `U ∈ H¹(ℝ³)³` that
satisfies (1.16) for the November profile and its residual, with

`‖U‖_{L²} ≤ 2 (1 + 4.29) / a^U · ε_U`,  `a^U = 0.0541`, `ε_U = 4.97·10⁻⁶`.

It is `exists_profilePerturbation_of_inputs` with the certificates `Residual.profile_residual_le` of
(4.65) and `Interaction.aggregate_le` of (4.85); (4.73) is proved inside. -/
theorem exists_profilePerturbation_of_remaining (h70 : CompensationNonneg)
    (h71 : StrainCompensation) (h72 : CompensationLe) (h74 : EvenCaptureLe h70 h72)
    (h76 : GramErrorsLe h70 h72) (h77 : EvenResidualLe) (h79 : EvenAmplificationLe)
    (h84 : EvenCoefficientsLe) (h86 : GradAggregateLe) :
    ∃ U : H, ProfilePerturbation Ubar profile.stationaryResidual epsU
      (2 * (1 + 429 / 100) / aU) U :=
  exists_profilePerturbation_of_inputs Residual.profile_residual_le h70 h71 h72 h74 h76 h77 h79 h84
    Interaction.aggregate_le h86

/-- **Propositions 1 and 2 (p. 6) for the November data, with (4.65) and (4.85) certified.**
Assume the bound of the raw residual of the eigenpair (which gives (4.66) and (4.67)), the
statements (4.68) to (4.72), (4.74) to (4.84), (4.86), (4.87) and the bound of `Θ_s`. Then there
are a divergence-free `U` with
(1.16) and `‖U‖_{L²} ≤ 2 (1 + 4.29) / a^U · ε_U`, and for this `U` a pair `(λ, v)` with (1.18),
`⟨v, v̄⟩ = 0` and `‖v‖_{L²} + |λ| ≤ 1700 (ε_v + ε_U)`.

It is `propositions_of_printed` with the certificates `Residual.profile_residual_le` and
`Interaction.aggregate_le`. -/
theorem propositions_of_remaining
    (hraw : RawResidualBound) (h68 : NormVbarLe) (h69 : NormGradVbarLe) (h70 : CompensationNonneg)
    (h71 : StrainCompensation) (h72 : CompensationLe) (h74 : EvenCaptureLe h70 h72)
    (h75 : OddCaptureLe h70 h72) (h76 : GramErrorsLe h70 h72) (h77 : EvenResidualLe)
    (h78 : OddResidualLe) (h79 : EvenAmplificationLe) (h80 : EvenGradAmplificationLe)
    (h81 : OddAmplificationLe) (h82 : OddGradAmplificationLe) (h83 : EvenForcingLe)
    (h84 : EvenCoefficientsLe) (h86 : GradAggregateLe) (h87 : EigenvalueFunctionalLe)
    (hΘs : ThetaSBound) :
    ∃ U : H, ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + 429 / 100) / aU) U ∧
      ∃ (lam : ℝ) (v : H), EigenpairPerturbation Ubar U lambdaBar vbarH1
        (eigenResidual vbar qbar lambdaBar) epsU epsV 1700 lam v :=
  propositions_of_printed Residual.profile_residual_le (eigenpair_residual_le_of_raw hraw)
    (eigenvalue_le_of_raw hraw) h68 h69 h70 h71 h72 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84
    Interaction.aggregate_le h86 h87 hΘs

/-- **The unstable eigenpair of Proposition 2 for the November data, with (4.65) and (4.85)
certified** (p. 6: "Hence, `(λ̃, ṽ)` is an eigenpair", "`ṽ` is nontrivial, and the
eigenvalue `λ̃` is strictly negative"). Under the hypotheses of `propositions_of_remaining`
there is a divergence-free `U ∈ H¹(ℝ³)³` with Proposition 1, and the linearization at
`Ũ = Ū + U` has a weak eigenvalue `μ = -λ̃ > 0.096` with a nonzero divergence-free
eigenfunction in `H¹(ℝ³)³`.

It is `exists_unstable_of_printed` with the certificates `Residual.profile_residual_le` and
`Interaction.aggregate_le`. -/
theorem exists_unstable_of_remaining
    (hraw : RawResidualBound) (h68 : NormVbarLe) (h69 : NormGradVbarLe) (h70 : CompensationNonneg)
    (h71 : StrainCompensation) (h72 : CompensationLe) (h74 : EvenCaptureLe h70 h72)
    (h75 : OddCaptureLe h70 h72) (h76 : GramErrorsLe h70 h72) (h77 : EvenResidualLe)
    (h78 : OddResidualLe) (h79 : EvenAmplificationLe) (h80 : EvenGradAmplificationLe)
    (h81 : OddAmplificationLe) (h82 : OddGradAmplificationLe) (h83 : EvenForcingLe)
    (h84 : EvenCoefficientsLe) (h86 : GradAggregateLe) (h87 : EigenvalueFunctionalLe)
    (hΘs : ThetaSBound) :
    ∃ U : H, ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + 429 / 100) / aU) U ∧
      ∃ μ : ℝ, 96 / 1000 < μ ∧ ∃ w : H, w ≠ 0 ∧ Stationary.divergenceCLM w = 0 ∧
        WeakEigenEquation (Ubar + Stationary.representative U) μ w :=
  exists_unstable_of_printed Residual.profile_residual_le (eigenpair_residual_le_of_raw hraw)
    (eigenvalue_le_of_raw hraw) h68 h69 h70 h71 h72 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84
    Interaction.aggregate_le h86 h87 hΘs

end NavierStokes.Nonuniqueness.Exact.November
