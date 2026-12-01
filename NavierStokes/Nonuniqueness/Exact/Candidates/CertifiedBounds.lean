/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.Printed
public import NavierStokes.Nonuniqueness.Exact.Candidates.Certified
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Final
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.Instance
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Bound
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.Bound
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.EvenForcingBound
public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Final
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Final
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.Enclosures
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.GradientTest
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.MassTest
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.EvenResidualBound
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Energy
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerFinal
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.Bound
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradBound
import FloatLib.Tactic.Interval

/-!
# Theorems 1 and 2 for the data of November 2026: the certificates of the numerical bounds

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Theorem 1 (p. 1), Theorem 2
(p. 4) and Section 4.5.1 (pp. 42-43).

## Motivation

`November.NumericalBounds` is the numerical input of Theorems 1 and 2 on the route of the paper: 22
displays of Section 4.5.1 and the bound of `Θ_s^v`. Which theorem about the November data, with a
certificate that the kernel checks, proves each of them?

## The idea

One constructor of `NumericalBounds` keeps the count. Each field is a certificate, and two are
hypotheses of this module, which `Candidates/Nonuniqueness.lean` fills with their theorems:

| Display | Proved by | What this module assumes |
|---|---|---|
| (4.65) | `Residual.profile_residual_le` | nothing |
| (4.66), (4.67) | `EigenResidual.eigenpair_residual_le`, `eigenvalue_le` | nothing |
| (4.68), (4.69) | `EigenResidual.norm_vbar_le`, `norm_grad_vbar_le` | nothing |
| (4.70), (4.72) | `compensation_nonneg`, `compensation_le` | nothing |
| (4.71) | `strain_compensation` | nothing |
| (4.73) | inside `le_profileForm_even`, `le_finiteRankForm_odd` | nothing |
| (4.74), (4.75), (4.76) | `even_capture_le`, `odd_capture_le`, `gram_errors_le` | nothing |
| (4.77) | `even_residual_le` | nothing |
| (4.78) | `OddMatrix.residual_le`, in `Candidates/Nonuniqueness.lean` | (4.78) |
| (4.79), (4.80) | `even_amplification_le`, `even_grad_amplification_le` | nothing |
| (4.81), (4.82) | `OddMatrix.amplification_le`, `OddMatrix.grad_amplification_le` | nothing |
| (4.83) | `even_forcing_le` | nothing |
| (4.84) | `even_coefficients_le` | nothing |
| (4.85) | `Interaction.aggregate_le` | nothing |
| (4.86) | `Gradient.aggregate_le` | nothing |
| (4.87) | `OddMatrix.eigenvalue_functional_le`, in `Candidates/Nonuniqueness.lean` | (4.87) |
| `Θ_s^v ≤ 33.6` | `OddMatrix.thetaSBound` | nothing |

The four displays (4.66) to (4.69) rest on the 2009 row checks of the residual of the eigenpair,
which the kernel has run (`EigenResidual.eigenRows_check`); (4.83) uses them too, for the mass
of the stored eigenfunction. The statements (4.74) to (4.76) are about the settings of
Section 4.2, which exist once (4.70) and (4.72) hold; they are stated here at the certificates
of these two.

So 21 of the 23 fields are theorems of the modules that this one imports, and 2 are hypotheses
here: the displays (4.78) and (4.87), both about the odd family. Their theorems,
`OddMatrix.residual_le` and `OddMatrix.eigenvalue_functional_le`
(`ExactCert/OddMatrix/OddFamilyBounds.lean`), stand above three families of node checks, which
this module does not import. `Candidates/Nonuniqueness.lean` applies `NumericalBounds.of_remaining`
to them and has Theorems 1 and 2 with no hypothesis.

## Main results

About **one example**, the data of November 2026. The first is conditional on its two
hypotheses; the second has none.

* `November.NumericalBounds.of_remaining`: the printed numbers of Section 4.5 from the 2 statements
  (4.78) and (4.87). With `NumericalBounds.exists_profileEigenpair` and
  `NumericalBounds.exists_lerayHopfFamily_bogovskii` it gives Theorem 2 (p. 4) and Theorem 1 (p. 1)
  with its last sentence from these 2 statements; `November.numericalBounds`
  (`Candidates/Nonuniqueness.lean`) is this theorem at their proofs.
* `November.exists_profilePerturbation`: Proposition 1 (p. 6) for the November profile, with no
  hypothesis: each of its eleven displays of Section 4.5.1 has a certificate.

## Relations

Proves `NumericalBounds` (`Candidates/Printed.lean`), to which
`NumericalBounds.exists_profileEigenpair` and `NumericalBounds.exists_lerayHopfFamily_bogovskii`
apply. Uses the certificates `Residual.profile_residual_le` (`ExactCert/Residual/`),
`EigenResidual.eigenpair_residual_le` to `norm_grad_vbar_le`
(`ExactCert/EigenResidual/Bound.lean`), `Interaction.aggregate_le` (`ExactCert/Interaction/`),
`compensation_nonneg`, `compensation_le` (`ExactCert/Compensation/Instance.lean`),
`strain_compensation` (`ExactCert/Strain/InnerFinal.lean`), `even_capture_le`, `odd_capture_le`,
`gram_errors_le`
(`ExactCert/Capture/Final.lean`), `even_amplification_le` (`ExactCert/TrialGram/Bound.lean`),
`even_grad_amplification_le` (`ExactCert/TrialGram/GradBound.lean`), `OddMatrix.amplification_le`
(`ExactCert/OddMatrix/MassTest.lean`), `OddMatrix.grad_amplification_le`
(`ExactCert/OddMatrix/GradientTest.lean`), `even_forcing_le`
(`ExactCert/ForcingGram/EvenForcingBound.lean`), `even_coefficients_le`
(`ExactCert/EvenQGram/Bound.lean`), `Gradient.aggregate_le` (`ExactCert/Gradient/Final.lean`),
`even_residual_le`
(`ExactCert/OperatorRows/EvenResidualBound.lean`), `OddMatrix.thetaSBound`
(`ExactCert/OddMatrix/Enclosures.lean`). `exists_profilePerturbation` is
`exists_profilePerturbation_of_remaining`
(`Candidates/Certified.lean`) at the certificates. That module holds the same step with the
certificates of (4.65) and (4.85) only: its `propositions_of_remaining` takes the bound of the raw
residual of the eigenpair, (4.68) to (4.72), (4.74) to (4.77), (4.79) to (4.84), (4.86) and the
bound of `Θ_s^v` as hypotheses too, next to (4.78) and (4.87). This module and `Constants/Web.lean`,
which registers the certified numbers, import all twenty-one certificates;
`Candidates/Certified.lean` imports those of (4.65) and (4.85). `November.numericalBounds`
(`Candidates/Nonuniqueness.lean`) uses `NumericalBounds.of_remaining`.

## What stays open

Nothing for Theorems 1 and 2: the 2 hypotheses of `NumericalBounds.of_remaining`, (4.78) and
(4.87), are theorems of `ExactCert/OddMatrix/OddFamilyBounds.lean`, and
`Candidates/Nonuniqueness.lean` has the two theorems for the November data with no hypothesis. In
this module they stay hypotheses. The existing proof of this level proves Theorem 1 with no
hypothesis, for its own stored data.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

set_option linter.missingDocs true

/-- **The printed numbers of Section 4.5 for the November data, from two bounds of the odd
family.** Assume the displays (4.78) and (4.87). Then every statement of `November.NumericalBounds`
holds: (4.65) to (4.72), (4.77), (4.79) to (4.86) and the bound of `Θ_s^v` by their
certificates, and (4.74) to (4.76) by the capture certificate.

So Theorem 2 and Theorem 1 of the paper hold for the November data under these 2 hypotheses:
apply `NumericalBounds.exists_profileEigenpair` and
`NumericalBounds.exists_lerayHopfFamily_bogovskii` to this theorem. Both hypotheses are theorems
(`OddMatrix.residual_le`, `OddMatrix.eigenvalue_functional_le`), and `November.numericalBounds`
(`Candidates/Nonuniqueness.lean`) is this theorem at them. -/
theorem NumericalBounds.of_remaining (h78 : OddResidualLe) (h87 : EigenvalueFunctionalLe) :
    NumericalBounds where
  profile_residual_le := Residual.profile_residual_le
  eigenpair_residual_le := EigenResidual.eigenpair_residual_le
  eigenvalue_le := EigenResidual.eigenvalue_le
  norm_vbar_le := EigenResidual.norm_vbar_le
  norm_grad_vbar_le := EigenResidual.norm_grad_vbar_le
  compensation_nonneg := November.compensation_nonneg
  strain_compensation := November.strain_compensation
  compensation_le := November.compensation_le
  even_capture_le := November.even_capture_le November.compensation_nonneg November.compensation_le
  odd_capture_le := November.odd_capture_le November.compensation_nonneg November.compensation_le
  gram_errors_le := November.gram_errors_le November.compensation_nonneg November.compensation_le
  even_residual_le := November.even_residual_le
  odd_residual_le := h78
  even_amplification_le := November.even_amplification_le
  even_grad_amplification_le := November.even_grad_amplification_le
  odd_amplification_le := OddMatrix.amplification_le
  odd_grad_amplification_le := OddMatrix.grad_amplification_le
  even_forcing_le := November.even_forcing_le
  even_coefficients_le := November.even_coefficients_le
  interaction_aggregate_le := Interaction.aggregate_le
  grad_aggregate_le := Gradient.aggregate_le
  eigenvalue_functional_le := h87
  thetaS := OddMatrix.thetaSBound

/-- **Proposition 1 (p. 6) for the November profile.** There is a divergence-free
`U ∈ H¹(ℝ³)³` that satisfies (1.16) for the November profile and its residual, with
`‖U‖_{L²} ≤ 2 (1 + 4.29) / a^U · ε_U`, `a^U = 0.0541`, `ε_U = 4.97·10⁻⁶`; the bound is about
`9.72·10⁻⁴`. No hypothesis is left. With `November.weakProfileResidual`,
`ProfilePerturbation.weakProfileEquation` makes `Ū + U` a weak solution of the profile equation. Its
smoothness and its far field are not in this statement (Propositions 3 and 4).

`exists_profilePerturbation_of_inputs` takes eleven displays of Section 4.5.1 ((4.73) is proved
inside): (4.65), (4.70), (4.71), (4.72), (4.74), (4.76), (4.77), (4.79), (4.84), (4.85) and (4.86).
All eleven are theorems. This is `exists_profilePerturbation_of_remaining` at their certificates. -/
theorem exists_profilePerturbation :
    ∃ U, ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + 429 / 100) / aU) U :=
  exists_profilePerturbation_of_remaining November.compensation_nonneg November.strain_compensation
    November.compensation_le
    (November.even_capture_le November.compensation_nonneg November.compensation_le)
    (November.gram_errors_le November.compensation_nonneg November.compensation_le)
    November.even_residual_le November.even_amplification_le November.even_coefficients_le
    Gradient.aggregate_le

/-- The lower bound `0.999` of the mass of the stored eigenfunction, which (4.83) takes from the
row checks of (4.66) (`forcingMass_le_integral`), is a case of the bound `0.999998` that the odd
family proves from its own rows (`OddFields.le_integral_inner_rawEigenfunction`). -/
example : type_of% @forcingMass_le_integral :=
  le_trans (by unfold forcingMassQ; push_cast; interval)
    OddFields.le_integral_inner_rawEigenfunction

end NavierStokes.Nonuniqueness.Exact.November
