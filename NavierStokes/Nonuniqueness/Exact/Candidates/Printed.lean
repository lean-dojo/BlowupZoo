/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.ApproximateSolution
public import NavierStokes.Nonuniqueness.Exact.Candidates.EigenpairPerturbation
public import NavierStokes.Nonuniqueness.Exact.LerayHopfFamily
public import NavierStokes.Nonuniqueness.Statement.OfUnstableProfile
import NavierStokes.Nonuniqueness.Profile.FarField
import FloatLib.Tactic.Interval

/-!
# Theorems 1 and 2 for the data of November 2026, from the printed numbers of Section 4.5

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, p. 42:

> **4.5 Numerical results.** We summarize below the numerical bounds used in the proof. […]
> The approximate fields and the matrix `Q` are the fixed candidates constructed in Sections 5
> and 6; the inequalities below are their certified bounds.

and p. 5: Propositions 1 and 2 with the asymptotics of Assumption 1 "will imply the two
properties in Theorem 2".

## Motivation

The numbers of the paper enter in one section: the displays (4.65) to (4.87) of Section 4.5.1,
with the bound of `Θ_s^v` on p. 46. Everything else is analysis. Is that so in Lean as well? If we
take these displays as one hypothesis about the November data, do Theorem 2 and Theorem 1 follow
along the route of the paper, with nothing else assumed?

## The idea

Yes. The structure `November.NumericalBounds` lists the displays that the proof uses, each as its
statement about the November fields: 22 numbered displays and the bound of `Θ_s^v`. The display
(4.73) is not in the list, because it is proved. From `NumericalBounds` the chain is the paper's:

* Assumption 1 for the November tuple needs (4.65), (4.66), (4.67)
  (`November.approximateSolution_of_inputs`);
* Propositions 1 and 2 need all of the list (`November.propositions_of_printed`, Sections 4.3,
  4.4 and the arithmetic of Sections 4.5.2 and 4.5.3);
* Theorem 2 is Propositions 1 to 4 together (`profileEigenpair_and_ne_zero`), with
  `1700 (ε_v + ε_U) < 0.0167 < 0.1131 ⩽ -λ̄` by (4.67);
* Theorem 1 is Section 2.2 for the profile of Theorem 2 (`exists_lerayHopfFamily_of_perturbations`).
  The angular datum of the November profile commutes with the rotations about the third axis,
  which is the one hypothesis of that theorem that the paper does not print.

## Main results

All of them are about **one example**, the data of November 2026, and all are implications from
`NumericalBounds`.

* `November.NumericalBounds` (a proposition): the printed numerical statements that the proof uses.
* `November.NumericalBounds.approximateSolution`: Assumption 1 (pp. 5-6) for the November tuple.
* `November.NumericalBounds.propositions`: Propositions 1 and 2 (p. 6).
* `November.NumericalBounds.exists_profileEigenpair`: Theorem 2 (p. 4) for the smooth member of the
  class of `Ũ = Ū + U`, for `ṽ = v̄ + v` and `λ̃ = λ̄ + λ`, with
  `ṽ ≠ 0`, where `U` and `(λ, v)` have the bounds of Propositions 1 and 2.
* `November.NumericalBounds.exists_lerayHopfFamily_bogovskii`: Theorem 1 (p. 1) with its last
  sentence, for the datum `u_loc = χ u_in - B(∇χ·u_in)` of the far field of the November profile.
* `November.NumericalBounds.exists_lerayHopfFamily`: the statement of
  `NavierStokes.Nonuniqueness.exists_lerayHopfFamily`, the theorem of the existing proof of this
  level, by the route of the paper.
* `November.NumericalBounds.statement`: the proposition `NavierStokes.Nonuniqueness.Statement` of
  the statement file of this level, with the end points of the exponents and the initial value.
  The profile and the eigenpair are those of Theorem 2; the step from them to the solutions is
  level 8's `Statement.of_unstableProfile`, not Section 2.2 as `Exact/Leray/` has it.

## Relations

Uses `propositions_of_printed`, `approximateSolution_of_inputs`, `profile_Ubar`,
`weakProfileResidual`, `weakEigenResidual`, `divergenceCLM_vbarH1`, `norm_massCLM_vbarH1` of
this folder, `profileEigenpair_and_ne_zero` (`Exact/Regularity/ProfileEigenpair.lean`),
`exists_lerayHopfFamily_of_perturbations` (`Exact/LerayHopfFamily.lean`) and level 8's
`CandidateCoefficients.angularDatum_axialRotation`. `NumericalBounds.of_remaining`
(`Exact/Candidates/CertifiedBounds.lean`) proves `NumericalBounds` from (4.78) and (4.87), and
`November.numericalBounds` (`Exact/Candidates/Nonuniqueness.lean`) from nothing. The existing
proof of this level proves `NavierStokes.Nonuniqueness.exists_lerayHopfFamily` with no hypothesis,
for its own stored data and by its own route.

## What stays open

`NumericalBounds` is a hypothesis in this module. `November.numericalBounds`
(`Exact/Candidates/Nonuniqueness.lean`) proves it, so Theorems 1 and 2 hold for the November data
with no hypothesis there. `Exact/Candidates/CertifiedBounds.lean` keeps the list of the
certificates. Two numbers of Section 4.5.3 are not in the conclusions: `|λ| < 0.00243` (4.103) and
`λ̃ < -0.1106` (p. 47); the theorems give `λ̃ < 0` and `|λ| ⩽ 1700 (ε_v + ε_U)`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open NavierStokes.SpectralProfile PDE PDE.Fluid.Stokes.Ball
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Topology Matrix

namespace NavierStokes.Nonuniqueness.Exact.November

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-- **The printed numerical statements of Section 4.5 that the proof uses, for the data of
November 2026** (arXiv:2509.25116v3, pp. 42-43 and 46): the displays (4.65) to (4.72) and (4.74)
to (4.87) of Section 4.5.1 and the bound `Θ_s^v ⩽ 33.6` of Section 4.5.3, each as its statement
about the November fields. (4.73) is proved and is not a field. The statements (4.74) to (4.76)
are about the settings of Section 4.2 for the November `Q`, which exist once (4.70) and (4.72)
hold, so they take these two as arguments.

This is the whole numerical input of Theorems 1 and 2 on the route of the paper. It is a
proposition, not an axiom: the theorems below take it as a hypothesis. -/
structure NumericalBounds : Prop where
  /-- (4.65): `‖E^U‖_{L²} ⩽ ε_U = 4.97·10⁻⁶`. -/
  profile_residual_le : ProfileResidualLe
  /-- (4.66): `‖E^v‖_{L²} ⩽ ε_v = 4.81·10⁻⁶`. -/
  eigenpair_residual_le : EigenpairResidualLe
  /-- (4.67): `λ̄ ⩽ -0.1131`. -/
  eigenvalue_le : EigenvalueLe
  /-- (4.68): `‖v̄‖_{L^∞} ⩽ 0.0319`. -/
  norm_vbar_le : NormVbarLe
  /-- (4.69): `‖∇v̄‖_{L^∞} ⩽ 0.0432`. -/
  norm_grad_vbar_le : NormGradVbarLe
  /-- (4.70): `Q ⪰ 0`. -/
  compensation_nonneg : CompensationNonneg
  /-- (4.71): `(∇Ū + ∇ᵀŪ)/2 + η₁ I + Q ⪰ 0` with `η₁ = 0.1909`. -/
  strain_compensation : StrainCompensation
  /-- (4.72): `‖λ_max(Q)‖_{L^∞} ⩽ 4.47`. -/
  compensation_le : CompensationLe
  /-- (4.74): `K₆^U ⩽ 0.449`. -/
  even_capture_le : EvenCaptureLe compensation_nonneg compensation_le
  /-- (4.75): `K₆^v ⩽ 0.445`. -/
  odd_capture_le : OddCaptureLe compensation_nonneg compensation_le
  /-- (4.76): `ε₃^U, ε₄^U, ε₃^v, ε₄^v ⩽ 2.8·10⁻⁷`, with `‖I - G_E‖_F < 1` in both settings, which
  the definition of `ε₄` assumes. -/
  gram_errors_le : GramErrorsLe compensation_nonneg compensation_le
  /-- (4.77): `Θ_r^U ⩽ 4.54·10⁻⁴`. -/
  even_residual_le : EvenResidualLe
  /-- (4.78): `Θ_r^v ⩽ 0.027`. -/
  odd_residual_le : OddResidualLe
  /-- (4.79): `Θ_φ^U ⩽ 4.29`. -/
  even_amplification_le : EvenAmplificationLe
  /-- (4.80): `Θ_∇φ^U ⩽ 4.8`. -/
  even_grad_amplification_le : EvenGradAmplificationLe
  /-- (4.81): `Θ_φ^v ⩽ 52.1`. -/
  odd_amplification_le : OddAmplificationLe
  /-- (4.82): `Θ_∇φ^v ⩽ 45.6`. -/
  odd_grad_amplification_le : OddGradAmplificationLe
  /-- (4.83): `Θ_F^U ⩽ 0.0638`. -/
  even_forcing_le : EvenForcingLe
  /-- (4.84): `Θ_Q^U ⩽ 5.25`. -/
  even_coefficients_le : EvenCoefficientsLe
  /-- (4.85): `(∑ᵢⱼ ‖φᵢ^U·∇φⱼ^U‖²_{L²})^{1/2} ⩽ 0.68`. -/
  interaction_aggregate_le : InteractionAggregateLe
  /-- (4.86): `(∑ⱼ ‖∇φⱼ^U‖²_{L^∞})^{1/2} ⩽ 0.37`. -/
  grad_aggregate_le : GradAggregateLe
  /-- (4.87): `M₅^v ⩽ 15`. -/
  eigenvalue_functional_le : EigenvalueFunctionalLe
  /-- `Θ_s^v ⩽ 33.6` (p. 46). -/
  thetaS : ThetaSBound

namespace NumericalBounds

variable (h : NumericalBounds)
include h

/-- **Assumption 1 (pp. 5-6) for the November data, from the printed numbers.** The tuple
`(Ū, P̄, v̄, q̄, λ̄)` with the residuals of its two equations, `ε_U = 4.97·10⁻⁶`,
`ε_v = 4.81·10⁻⁶` and the angular datum of `Ū` satisfies Assumption 1. Only (4.65), (4.66) and
(4.67) are used; every other clause is a theorem about the November fields. -/
theorem approximateSolution :
    ApproximateSolution Ubar Pbar vbar qbar lambdaBar profile.stationaryResidual
      (eigenResidual vbar qbar lambdaBar) epsU epsV datum :=
  approximateSolution_of_inputs h.profile_residual_le h.eigenpair_residual_le h.eigenvalue_le

/-- **Propositions 1 and 2 (p. 6) for the November data, from the printed numbers.** There are
a divergence-free `U ∈ H¹(ℝ³)³` with (1.16) and `‖U‖_{L²} ⩽ 2 (1 + 4.29) / a^U · ε_U`, and for
this `U` a pair `(λ, v)` with `div v = 0`, (1.18), `⟨v, v̄⟩ = 0` and
`‖v‖_{L²} + |λ| ⩽ 1700 (ε_v + ε_U)`.
This is `propositions_of_printed` with its 23 hypotheses read from `NumericalBounds`. -/
theorem propositions :
    ∃ U : H, ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + 429 / 100) / aU) U ∧
      ∃ (lam : ℝ) (v : H), EigenpairPerturbation Ubar U lambdaBar vbarH1
        (eigenResidual vbar qbar lambdaBar) epsU epsV 1700 lam v :=
  propositions_of_printed h.profile_residual_le h.eigenpair_residual_le h.eigenvalue_le
    h.norm_vbar_le h.norm_grad_vbar_le h.compensation_nonneg h.strain_compensation h.compensation_le
    h.even_capture_le h.odd_capture_le h.gram_errors_le h.even_residual_le h.odd_residual_le
    h.even_amplification_le h.even_grad_amplification_le h.odd_amplification_le
    h.odd_grad_amplification_le h.even_forcing_le h.even_coefficients_le h.interaction_aggregate_le
    h.grad_aggregate_le h.eigenvalue_functional_le h.thetaS

/-- The bound of Proposition 2 is below the instability margin: `1700 (ε_v + ε_U) < -λ̄`, since
the left side is below `0.0167` and `λ̄ ⩽ -0.1131` by (4.67). -/
theorem small : (1700 : ℝ) * (epsV + epsU) < -lambdaBar := by
  have h67 : lambdaBar ≤ -(1131 / 10000) := h.eigenvalue_le
  have hs : (1700 : ℝ) * (epsV + epsU) < 167 / 10000 := by rw [epsV, epsU]; interval
  linarith

/-- **Theorem 2 of Hou, Wang and Yang for the November data, from the printed numbers**
(arXiv:2509.25116v3, p. 4). There are `U`, `v ∈ H¹(ℝ³)³` and `λ` such that
`(Ũ, ṽ, λ̃) = (smoothProfile Ū U, v̄ + v, λ̄ + λ)` is a weak solution of (1.12) with
`Ũ ∈ H¹_loc`, `ṽ ∈ H¹` and `λ̃ < 0`, `Ũ` is smooth, and `Ũ` has the far field (1.13) with the
angular datum of the November profile, which satisfies (1.8). Also `ṽ ≠ 0`, and `U` and
`(λ, v)` have the conclusions of Propositions 1 and 2, so the exact triple is as close to the
November data as these say.

The proof is the paper's: Propositions 1 and 2 give `U` and `(λ, v)`, Proposition 3 makes
`Ū + U` smooth, and Proposition 4 gives its far field. -/
theorem exists_profileEigenpair :
    ∃ (U v : H) (lam : ℝ),
      ProfileEigenpair (smoothProfile Ubar U) (vbarH1 + v) (lambdaBar + lam) datum ∧
          vbarH1 + v ≠ 0 ∧
      ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + 429 / 100) / aU) U ∧
      EigenpairPerturbation Ubar U lambdaBar vbarH1
          (eigenResidual vbar qbar lambdaBar) epsU epsV 1700
        lam v := by
  obtain ⟨U, h1, lam, v, h2⟩ := h.propositions
  obtain ⟨h3, hv⟩ := profileEigenpair_and_ne_zero profile_Ubar weakProfileResidual
    h1 h2 weakEigenResidual divergenceCLM_vbarH1 norm_massCLM_vbarH1 h.small
  exact ⟨U, v, lam, h3, hv, h1, h2⟩

/-- **Theorem 1 of Hou, Wang and Yang for the November data, from the printed numbers**
(arXiv:2509.25116v3, p. 1). There are a Bogovskii operator `B` of the shells, a radius `R ⩾ 1`
and a sequence `u 0, u 1, …` of pairwise distinct suitable Leray–Hopf solutions on
`ℝ³ × [0, 1]` with the datum `u_loc = χ u_in - B(∇χ·u_in)`, where `u_in(x) = |x|⁻¹ A(x/|x|)` is
the far field of the November profile. The datum has compact support, is smooth away from the
origin and lies in `L^q` for `q < 3`; the solutions lie in `L^s([0, 1]; L^q)` for `q ⩾ 2`,
`3/q + 2/s > 1`, and are smooth for positive times. These are the clauses of level 8's
`LerayHopfFamily`, which has real exponents `1 ⩽ q < 3` for the datum and `s ⩾ 1`. No
`u n` satisfies the condition (1.3) of Prodi and Serrin on any interval `[0, T)`.

The proof is the paper's: Theorem 2 gives the profile, and Section 2.2 builds the solutions
`u = ũ + u_cut + u_cor` from the fixed points of (2.30). -/
theorem exists_lerayHopfFamily_bogovskii :
    ∃ (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3) (R : ℝ) (u : ℕ → ℝ → ℝ^3 → ℝ^3),
      IsBogovskiiShell B ∧ 1 ≤ R ∧
      LerayHopfFamily (bogovskiiDatum B (fun x ↦ ‖x‖⁻¹ • datum x) R) u ∧
      ∀ (n : ℕ) (T : ℝ), 0 < T → ¬IsProdiSerrin T (u n) := by
  obtain ⟨U, h1, lam, v, h2⟩ := h.propositions
  exact exists_lerayHopfFamily_of_perturbations profile_Ubar
    (fun φ x ↦ profile.angularDatum_axialRotation φ x) weakProfileResidual h1 h2
    weakEigenResidual divergenceCLM_vbarH1 norm_massCLM_vbarH1 h.small

/-- **The theorem of the existing proof of this level, by the route of the paper.** From the
printed numbers of Section 4.5 for the November data: a datum and a sequence of solutions with
level 8's `LerayHopfFamily` exist. This is word for word the statement of
`NavierStokes.Nonuniqueness.exists_lerayHopfFamily`, which the existing proof establishes with no
hypothesis for its own stored data; the `example` below lets Lean compare the two statements. -/
theorem exists_lerayHopfFamily : ∃ (u₀ : ℝ^3 → ℝ^3) (u : ℕ → ℝ → ℝ^3 → ℝ^3), LerayHopfFamily u₀ u :=
  let ⟨_, _, u, _, _, hu, _⟩ := h.exists_lerayHopfFamily_bogovskii
  ⟨_, u, hu⟩

example : type_of% @Nonuniqueness.exists_lerayHopfFamily := h.exists_lerayHopfFamily

/-- **The proposition of the statement file of this level, from the printed numbers.** From the
printed numbers of Section 4.5 for the November data, the proposition
`NavierStokes.Nonuniqueness.Statement` of the statement file holds: Theorem 1 with the end points
`q = ∞` and `s = ∞` of the mixed norms, every `q < 3` for the datum, and `u(0) = u_in` almost
everywhere. `LerayHopfFamily`, the printed form, asks for none of the three.

The profile and the unstable eigenpair are those of Theorem 2, by the route of the paper
(`NumericalBounds.propositions`, `unstableProfileOfWeak`). The step from an unstable profile to the
solutions is `Statement.of_unstableProfile`, the theorem of the existing proof of this level for
every unstable profile. It is not Section 2.2 as the modules of `Exact/Leray/` have it; those
prove the printed form (`NumericalBounds.exists_lerayHopfFamily_bogovskii`). -/
theorem statement : Nonuniqueness.Statement := by
  obtain ⟨U, h1, lam, v, h2⟩ := h.propositions
  exact Nonuniqueness.Statement.of_unstableProfile
    ((unstableProfileOfWeak profile_Ubar h1.divergenceFree
      (h1.weakProfileEquation weakProfileResidual)
      (h2.exists_unstable weakEigenResidual divergenceCLM_vbarH1 norm_massCLM_vbarH1
        h.small)).toAxisymmetric
      (fun φ x ↦ profile.angularDatum_axialRotation φ x))

end NumericalBounds

end NavierStokes.Nonuniqueness.Exact.November
