/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.Space
public import NavierStokes.Unforced.Torus.Main
public import NavierStokes.Unforced.Weak.Main
public import NavierStokes.Unforced.Frac.SpaceExports
public import NavierStokes.Unforced.Frac.TorusBlowupExports
public import NavierStokes.Unforced.Cert.Main
public import NavierStokes.Unforced.Cert.ExtendedMain
public import NavierStokes.Unforced.Cert.CoerciveMain
public import NavierStokes.Unforced.Cert.ExtendedCoerciveMain
public import NavierStokes.Unforced.FracCert.Main
public import NavierStokes.Unforced.FracCell.FinalChain
public import NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed
public import NavierStokes.Unforced.CertTorus.CertificateCorollary

/-!
# The theorems of the statement files on the Navier–Stokes equations without a force

The 27 theorems here are implications, and those that end in a breakdown assume a profile, a
certificate or a cell system, of which Lean knows no instance. `Breakdown.breakdown_on_space` is the
first: if `PeriodicSimilarityProfileExists` holds, then for every `ν > 0` some smooth
divergence-free initial velocity with compact support on `ℝ³` starts no smooth solution of bounded
energy. Most carry the names and the statements of the statement files of
`ComparatorChallenges/NavierStokesUnforced/`, so that the two can be compared, and
`NavierStokes.Unforced.Outline` chains them.

## Motivation

Which theorems does the Lean package of Alpöge and Buckmaster prove about the Navier–Stokes
equations without a force, and from which hypotheses? This module is the solution file of the
package. It has 27 theorems: 24 under the names and with the statements that the statement
files of `ComparatorChallenges/NavierStokesUnforced/` fix, so that the statements can be
compared one by one, and three consequences. Each is an implication. The module bears on the
question `unforced` of the site, "How far is this forced blowup from a blowup without a force,
and what must be given up to get one?", which comes from Hou's second question `force`. Here
the force is zero, and what is given up is that each theorem on the breakdown assumes a
profile, a certificate or a cell system.

## The idea

Read from the conclusion back, the argument is this. A blowup that is self-similar up to a period
is described by a profile: a nonzero solution of the Navier–Stokes equations in self-similar
variables that returns to itself after a period, up to an isometry of space. Near a profile there
is a solution from smooth data with compact support that follows the profile up to the blowup
time. Its velocity and gradient are bounded on each compact interval before that time, and a
smooth solution of bounded energy with the same datum agrees with such a solution. So no global
smooth solution of bounded energy starts from these data. This is the first group of theorems:
from a profile, or from a weak profile, to the breakdown of smooth solutions.

A profile is not written down. It is found near an approximate profile by a fixed point
argument, which needs a coercive estimate for the equations linearized at the approximate
profile, bounds on the amount by which the approximate profile fails to solve the equations, and
smallness conditions. A certificate is data with these conditions. The second group says that a
certificate, in either of its two forms, gives a weak profile. The third group gives sufficient
conditions for the coercive estimate, in terms of weights attached to the modes of a
perturbation in time and in the angle about an axis. A cell system is a form of the hypothesis
whose conditions are stated on a mesh of cells, and the fourth group goes from a cell system to
the breakdown. The fifth group is the same chain for the dissipation `ν(−Δ)^α`, `1 < α < 5/4`.

The mathematics is in the library. A theorem here is a theorem of the library under the name
of the statement file, or a composition of two theorems of this module.

## Main results

All 27 theorems are implications, for **all** data that satisfy the hypothesis. Those that end
in a breakdown or in a profile are conditional: no instance of their hypothesis (a profile, a
weak profile, a certificate or a cell system) is known in Lean. The theorems on the coercive
estimate and the auxiliary facts are general statements, for all weights, profiles and
perturbations of their classes. None of them gives a certificate.

* **all** `Breakdown.breakdown_on_space`, `Breakdown.breakdown_on_torus`: a profile gives the
  breakdown on `ℝ³`, and on the torus.
* **all** `Breakdown.breakdown_on_space_of_weak`: a weak profile gives the breakdown on `ℝ³`.
* **all** `Breakdown.certificate_orbit`, `Breakdown.extended_certificate_orbit`: a certificate,
  in either form, gives a weak profile.
* **all** `Breakdown.certificate_breakdown_on_space`,
  `Breakdown.extended_certificate_breakdown_on_space`: so a certificate, in either form, gives
  the breakdown on `ℝ³`.
* **all** `Breakdown.CellLayerSystem.breakdownOnSpace_of_cell_system_condition`,
  `Breakdown.CellLayerSystem.breakdownOnTorus_of_cell_system_condition`,
  `Breakdown.CellLayerSystem.breakdownOnSpaceAndTorus_of_cell_system_condition`: a cell system
  gives the breakdown on `ℝ³`, on the torus, and both.
* **all** `Breakdown.ModeWeights.multiplier_density`,
  `Breakdown.PieceWeights.piece_multiplier_density`,
  `Breakdown.CoerciveWeak.pieceMultiplierDensityWeak`: for admissible weights and every
  perturbation that solves the linearized equations, a multiplier field of controlled size and
  an inequality for the integral of a density. The three forms are for weights attached to
  modes, for weights defined piece by piece, and for a profile with a weak second derivative.
* **all** `Breakdown.ModeWeights.multiplierInequality_of_density`,
  `Breakdown.PieceWeights.multiplierInequality_of_pieceDensity`,
  `Breakdown.CoerciveWeak.extendedCoerciveClause_of_pieceData`: a lower bound of that density
  gives the multiplier inequality of a certificate, and the coercive estimate of an extended
  certificate.
* **all** `Breakdown.ModeWeights.mode_azimuthal_gain`,
  `Breakdown.ModeWeights.stretch_mean_bound`: two estimates for every perturbation, for the
  modes of high azimuthal order and for the stretching term.
* **all** `Breakdown.isExtendedCertificate_withUnitWeight`,
  `Breakdown.isExtendedCertificate_atProfile`,
  `Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm`,
  `Breakdown.CoerciveWeak.vortGradMap_secondDerivField`: four auxiliary facts, on the two
  normal forms of an extended certificate and on second derivatives.
* **all** `Breakdown.fractional_breakdown_on_space`, `Breakdown.fractional_breakdown_on_torus`,
  `Breakdown.SteadyCert.fracCertificate_profile`, `Breakdown.fractional_certificate_breakdown`,
  `Breakdown.CellCert.CellSystem.fractional_breakdown_of_cell_system`: the chain for the
  dissipation `ν(−Δ)^α` with `1 < α < 5/4`: from a rotating profile, from a certificate, and
  from a cell system for `α = 501/500`.

## Relations

Each theorem restates one theorem of the library, except the three compositions named below.

* Profile and weak profile: `Breakdown.breakdownOnSpace_of_profile`
  (`NavierStokes.Unforced.Uniqueness.Space`), `Breakdown.Periodic.breakdownOnTorus_of_profile`
  (`NavierStokes.Unforced.Torus.Main`) and `Breakdown.breakdownOnSpace_of_weak`
  (`NavierStokes.Unforced.Weak.Main`).
* Certificates: `Breakdown.certificate_orbit_proved` (`NavierStokes.Unforced.Cert.Main`) and
  `Breakdown.extended_certificate_orbit_proved` (`NavierStokes.Unforced.Cert.ExtendedMain`),
  and for the two normal forms of an extended certificate
  `Breakdown.Cert.extendedUnitWeightHolds` and `Breakdown.Cert.extendedAtProfileHolds`.
* The coercive estimate: `Breakdown.ModeWeights.multiplier_density_proved`,
  `Breakdown.ModeWeights.mode_azimuthal_gain_proved`,
  `Breakdown.ModeWeights.stretch_mean_bound_proved`,
  `Breakdown.ModeWeights.multiplierInequality_of_density_proved`,
  `Breakdown.PieceWeights.piece_multiplier_density_proved` and
  `Breakdown.PieceWeights.multiplierInequality_of_pieceDensity_proved`
  (`NavierStokes.Unforced.Cert.CoerciveMain`);
  `Breakdown.CoerciveWeak.pieceMultiplierDensityWeakHolds_proof` and
  `Breakdown.CoerciveWeak.extendedCoerciveClause_of_pieceData_proved`
  (`NavierStokes.Unforced.Cert.ExtendedCoerciveMain`);
  `Breakdown.CoerciveWeak.weakSecondDerivSymmetricHolds_proof` and
  `Breakdown.CoerciveWeak.vortGradMapSecondDerivFieldHolds_proof`.
* Cell system: `Breakdown.CellLayerSystem.spaceBreakdown_of_cell_system_condition`
  (`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed`),
  `Breakdown.CellLayerSystem.torusBreakdown_of_cell_system_condition` and
  `Breakdown.CellLayerSystem.spaceAndTorusBreakdown_of_cell_system_condition`
  (`NavierStokes.Unforced.CertTorus.CertificateCorollary`).
* Fractional dissipation: `Breakdown.fracBreakdownOnSpace`
  (`NavierStokes.Unforced.Frac.SpaceExports`), `Breakdown.fracBreakdownOnTorus`
  (`NavierStokes.Unforced.Frac.TorusBlowupExports`),
  `Breakdown.SteadyCert.fracCertificate_profile_proved` (`NavierStokes.Unforced.FracCert.Main`)
  and `Breakdown.CellCert.FinalCellSystem.fractional_breakdown_of_cell_system_of_parts`
  (`NavierStokes.Unforced.FracCell.FinalChain`).

Three theorems are compositions inside this module: `Breakdown.certificate_breakdown_on_space`,
`Breakdown.extended_certificate_breakdown_on_space` and
`Breakdown.fractional_certificate_breakdown`. No statement file states them. The statement
files state the other 24: 21 with a hole in place of the proof, and three with a proof in place
that rests on theorems left open there. The six configurations beside the statement files pair
them with this module and list 19 of the theorems. The file `NOTICE` of the package says in
words what each statement file contains.

`NavierStokes.Unforced.Outline` chains the theorems: a cell system contains an extended
certificate, a certificate gives a weak profile, a weak profile gives a profile, and a profile
gives the two conclusions. With `NavierStokes.Unforced.Clay` the two conclusions give the Clay
alternatives (C) and (D) in the form of level 7, with the zero force.
`NavierStokes.Unforced.Relations` derives four of the theorems again from that chain.

## What stays open

The certificate. The paper gives the hash of a certificate that is not released, and says that
its conditions were checked by interval arithmetic outside Lean. Lean has checked none of them.
No instance of a hypothesis of the theorems on the breakdown is known in Lean: no profile, no
weak profile, no certificate in either form, no cell system, and none of their analogues for
fractional dissipation. So no theorem here says that a solution without a force breaks down.
The statements say that no global smooth solution of a class exists. The blowup time, the rate
and the convergence to the profile, which the paper states, are not in them. The two theorems
that give a weak profile from a certificate do not say that it is near the approximate
profile.
-/

@[expose] public section

namespace Breakdown

/-- **From a profile to breakdown on `ℝ³`.** If a profile exists
(`PeriodicSimilarityProfileExists`, a hypothesis which Lean does not prove), then for every
viscosity `ν > 0` there is a smooth, compactly supported, divergence-free initial velocity `u₀`
on `ℝ³` such that no smooth solution `(u, p)` of `∂ₜu + (u·∇)u = νΔu − ∇p`, `div u = 0` from
`u₀` on `[0, ∞) × ℝ³` has `∫ |u(t, x)|² dx` bounded for `t ≥ 0` (`BreakdownOnSpace`). This is an
implication, for all profiles. Lean has no profile. The energy is a lower integral, and the
equations are asked at the times `t > 0`: see `BreakdownOnSpace` and `IsSmoothSolution`.
Statement file: `Challenge.lean`.

It matters because it reduces the breakdown without a force to the existence of one profile,
and because `NavierStokes.Unforced.breakdownR3_of_breakdownOnSpace` turns the conclusion into
alternative (C) of the Clay problem in the form of level 7, with the force equal to zero. The
authors note that the paper states its theorem for viscosity one and for the solutions that it
constructs, with a blowup rate and the convergence to the profile. These are not in this
statement.

Proof: `breakdownOnSpace_of_profile` of the library. A profile gives a periodic orbit of the
self-similar flow in a Hilbert space (`profileOrbit_holds`). By the transfer theorem
(`transferHolds_of_dichotomy`) there is a mild solution on `[0, 1)`, from smooth divergence-free
data with compact support, that converges to the orbit in self-similar variables as `t → 1`
(`exists_blowup_datum`). A smooth solution of bounded energy from the same data would agree
with it (`agree_of_mildRegular`) and be continuous at `t = 1`, which the nonzero orbit excludes
(`false_of_orbit_rate`). Scaling gives every viscosity (`breakdownOnSpace_of_unit_viscosity`). -/
theorem breakdown_on_space (h : PeriodicSimilarityProfileExists) : BreakdownOnSpace :=
  breakdownOnSpace_of_profile h

/-- **From a profile to breakdown on the torus.** If a profile exists
(`PeriodicSimilarityProfileExists`, a hypothesis which Lean does not prove), then for every
viscosity `ν > 0` there is a smooth divergence-free initial velocity `u₀` of period one in each
coordinate such that no smooth solution `(u, p)` from `u₀` on `[0, ∞) × ℝ³` has a velocity of
period one in each coordinate at every time `t ≥ 0` (`BreakdownOnTorus`). The pressure of the
solutions that are excluded need not be periodic. This is an implication, for all profiles.
Statement file: `Challenge.lean`.

It matters because the torus is the second setting of the Clay problem:
`NavierStokes.Unforced.breakdownPeriodic_of_breakdownOnTorus` turns the conclusion into
alternative (D) in the form of level 7, with the force equal to zero.

Proof: `Periodic.breakdownOnTorus_of_profile` of the library. From a profile it obtains smooth
periodic data with a mild solution on the torus that is unbounded on a finite interval of time
(`Periodic.TorusBlowup`, by `Periodic.torusBlowup_of_parts`). Then
`Periodic.breakdownOnTorus_of_torusBlowup` excludes a smooth solution with periodic velocity.
From such a solution a change of frame gives one from the same data whose pressure is periodic
too (`Periodic.MovingFrameReduction`). That one is a mild solution
(`Periodic.SmoothPeriodicIsMild`), mild solutions are unique (`Periodic.mildUniqueness`), and a
smooth solution is bounded on a compact interval of time. Scaling gives every viscosity. -/
theorem breakdown_on_torus (h : PeriodicSimilarityProfileExists) : BreakdownOnTorus :=
  Periodic.breakdownOnTorus_of_profile h

/-- **From a weak profile to breakdown on `ℝ³`.** If a weak profile exists
(`WeakPeriodicSimilarityProfileExists`, a hypothesis which Lean does not prove), then
`BreakdownOnSpace` holds, the conclusion of `breakdown_on_space`: for every `ν > 0` there are
smooth, compactly supported, divergence-free data on `ℝ³` without a global smooth solution of
bounded energy. This is an implication, for all weak profiles. Statement file:
`Challenge.lean`.

It matters because a fixed point argument gives a weak solution of the profile equations, with
the integrability of the energy class and no more. This is the hypothesis that
`certificate_orbit` and `extended_certificate_orbit` supply.

Proof: `breakdownOnSpace_of_weak` of the library. A weak profile gives a periodic orbit of the
self-similar flow, without a smooth profile in between (`WeakProfile.weakOrbitOfParts_holds`).
An orbit gives the statement by the transfer theorem and the uniqueness of smooth solutions, as
in `breakdown_on_space` (`WeakProfile.breakdownOnSpace_of_orbit`). -/
theorem breakdown_on_space_of_weak (h : WeakPeriodicSimilarityProfileExists) : BreakdownOnSpace :=
  breakdownOnSpace_of_weak h

/-- **Fractional dissipation: from a rotating profile to breakdown on `ℝ³`.** Let `1 < α < 5/4`.
The equations are `∂ₜu + (u·∇)u + ν(−Δ)^α u = −∇p`, `div u = 0`, where `(−Δ)^α` is written as a
normalized singular integral of the second order remainder of the field (`fractionalPowerAt`).
If a rotating profile exists (`RotatingFractionalProfileExists α`, a hypothesis which Lean does
not prove), then for every viscosity `ν > 0` there is a smooth, compactly supported,
divergence-free initial velocity on `ℝ³` from which no solution that is smooth on
`[0, ∞) × ℝ³` has bounded energy (`FractionalBreakdownOnSpace α`).

A rotating profile is a nonzero smooth divergence-free field `U` with a smooth pressure `P`
that solves, for some viscosity `ν > 0` and some rate `a`, the equations of a self-similar
profile in a frame that turns at the constant rate `a` about the third axis:
`(1 − 1/(2α)) U + (1/(2α)) (y·∇)U + a ((Jy·∇)U − JU) + ν(−Δ)^α U + (U·∇)U + ∇P = 0` with
`Jy = (−y₁, y₀, 0)` (`rotatingProfileResidual`). It decays: for every `j` there is `C` with
`‖∇ʲU(y)‖ ≤ C (1 + |y|)^(−(2α−1+j))`, and `∇^(j+1)P` and `∇ʲ(−Δ)^αU` are bounded by
`C (1 + |y|)^(−(4α−1+j))`. Also `(−Δ)^α U` is asked to be smooth.

This is an implication, for all `α` of the range and all rotating profiles. As in
`BreakdownOnSpace`, the energy is a lower integral and the equations are asked at the times
`t > 0`. The authors say that the paper does not use the theorems on fractional dissipation.
Statement file: `FractionalChallenge.lean`. Proof: `fracBreakdownOnSpace` of the library. -/
theorem fractional_breakdown_on_space (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    (h : RotatingFractionalProfileExists α) : FractionalBreakdownOnSpace α :=
  fracBreakdownOnSpace α hα₁ hα₂ h

/-- **Fractional dissipation: from a rotating profile to breakdown on the torus.** Let
`1 < α < 5/4`. If a rotating profile exists (`RotatingFractionalProfileExists α`, a hypothesis
which Lean does not prove), then for every viscosity `ν > 0` there is a smooth divergence-free
initial velocity of period one in each coordinate from which no solution of
`∂ₜu + (u·∇)u + ν(−Δ)^α u = −∇p`, `div u = 0` that is smooth on `[0, ∞) × ℝ³` has a velocity of
period one in each coordinate at every time `t ≥ 0` (`FractionalBreakdownOnTorus α`). The
pressure need not be periodic. This is an implication, for all `α` of the range and all
rotating profiles. Statement file: `FractionalChallenge.lean`. Proof: `fracBreakdownOnTorus` of
the library. -/
theorem fractional_breakdown_on_torus (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    (h : RotatingFractionalProfileExists α) : FractionalBreakdownOnTorus α :=
  fracBreakdownOnTorus α hα₁ hα₂ h

section

open scoped ContDiff ENNReal
open MeasureTheory

/-- **A certificate gives a weak profile.** If a certificate exists (`CertificateHypothesis`: a
number `k` and data `CertificateData k` with the conditions `IsCertificate`; a hypothesis which
Lean does not prove), then a weak profile exists (`WeakPeriodicSimilarityProfileExists`).

A certificate has, for each parameter of a box in `ℝᵏ`, a period and an approximate profile
that is twice continuously differentiable, with a pressure; `k` auxiliary fields with
multipliers; weights, pinning fields, slope matrices and constants. Its conditions are a
coercive estimate for the equations linearized at each approximate profile, bounds on the
amount by which each approximate profile fails to solve the equations, a lower bound for a
frozen quadratic form, symmetries, and smallness, slope, inclusion and nondegeneracy
inequalities. The coercive estimate is an estimate for every perturbation, and the bound of the
frozen form is one for every stationary field of a class. The other conditions are about the
given functions and numbers. The zero profile is excluded: the condition `nontrivial` asks
`4 ε²/w₀ < ∫₀¹∫ |∇W|² dy dσ` for the approximate profiles `W`, with `ε = d.sizeBound` and
`w₀ = d.weight`.

This is an implication, for all certificates. The conclusion is that a weak profile exists and
no more: the statement does not say that it is near the approximate profile. This is the
earlier of the two forms of a certificate. The authors say that the paper uses the form of
`extended_certificate_orbit`. Statement file: `CertificateChallenge.lean`.

Proof: `certificate_orbit_proved` of the library. Its assembly
`Cert.certificate_orbit_of_nodes` shows the plan. For each parameter of the box a contraction
gives one small correction of the approximate profile that solves the equations with the
auxiliary fields as a further force and meets the pinning conditions
(`Cert.HeldExistsUniqueHolds`). The total multiplier of the auxiliary fields is continuous in
the parameter (`Cert.MultiplierContinuityHolds`) and vanishes at some parameter of the box
(`Cert.ExistsZeroHeldHolds`). There the approximate profile plus the correction solves the weak
equations and is not zero (`Cert.HeldWeakEquationHolds`, `Cert.HeldNonzeroHolds`). -/
theorem certificate_orbit (h : CertificateHypothesis) : WeakPeriodicSimilarityProfileExists :=
  certificate_orbit_proved h

end

section

open scoped ContDiff ENNReal
open MeasureTheory

namespace ModeWeights

variable {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ)

/-- **The density inequality for weights attached to modes.** Here `m` are weights for the
modes of a perturbation, `P` is a period, `b` are bounds for a profile and `w` is a weight
function. Let `W` be a profile that is twice continuously differentiable in `(σ, y)`, of period
one in `σ` and divergence-free, with `‖∇ʲW(σ, y)‖ ≤ D/(1 + |y|)^(j+1)` for `j ≤ 2`. Assume that
the weights are admissible (`IsAdmissible`, with the constants `w₀`, `epsSup`, `epsGradSup` and
`ratio`), that the bounds are valid for `W` (`FlowBounds.IsValid`), that `w` is bounded above,
and that the auxiliary fields `actᵢ` are measurable, of period one and square integrable over a
period.

Take a perturbation `(v, G, H, g)` (`IsPerturbation`: a field `v` with its weak gradient `G`,
its weak second derivative `H` and its transport derivative `g = (1/P) ∂_σ v + ½v + ½(y·∇)v`,
taken in the weak sense), numbers `κᵢ` and a right-hand side `F` that is measurable, of period
one and square integrable over a period. Here `σ` is the time in which the period is one.
Assume that `v` solves the equations linearized about `W` with the right-hand side `F`:
`g + (W·∇)v + (v·∇)W − Δv + ∑ᵢ κᵢ actᵢ = F` up to a gradient, tested against divergence-free
fields (`IsRightSide`). Then there is a multiplier field `M` (`IsMultiplierField`) with:
* the frequency seminorm `N = m.frequencySeminormSq P v` is finite;
* `‖M‖ ≤ a √(c E + cμ N)`, with the `L²` norm over a period (`periodNorm`), the weighted energy
  `E = ∫₀¹∫ (|Δv|² + w |∇v|²) dy dσ` (`weightedEnergy`), the constants `c`, `cμ` of `m` and
  `a = √((1 + epsSup + epsGradSup/√w₀)²/c + ratio/cμ)` (`multiplierConstant`);
* `∫₀¹∫ ρ dy dσ ≤ ⟨F, M⟩ − c E − cμ N − ∑ᵢ κᵢ ⟨actᵢ, M⟩` (`multiplierGap`), with the pairing
  `⟨F, M⟩ = ∫₀¹∫ F·M dy dσ` (`periodPairing`). The density `ρ` is a sum over the modes of a
  quadratic form in the amplitudes of the mode of `v`, `∇v`, `curl v`, `∇²v` and `∇ curl v`,
  plus the stretching term (`stretchForm`).

The last inequality is written between numbers of `[0, ∞]`. The positive parts of the terms of
`ρ` and the negative part of the right side stand on the left, the other parts on the right
(`densityPos`, `densityNeg`). So it has a meaning without integrability of `ρ`.

This holds for all weights, bounds, profiles and perturbations with these properties. It
matters because a lower bound of `∫₀¹∫ ρ` then gives the coercive estimate of a certificate
(`multiplierInequality_of_density`). Statement file: `CoerciveChallenge.lean`. Proof:
`multiplier_density_proved` of the library. -/
theorem multiplier_density {k : ℕ} (Γ : Set Symmetry) (W : ℝ → Space → Space)
    (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio) (hb : b.IsValid m W)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) :
    ∀ v G H g, IsPerturbation Γ P v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide W act κ v G g F →
      ∃ M, m.IsMultiplierField v G H M ∧
        m.frequencySeminormSq P v < ⊤ ∧
        periodNorm M ≤ m.multiplierConstant w₀ epsSup epsGradSup ratio
          * Real.sqrt (m.c * weightedEnergy w G H + m.cμ * (m.frequencySeminormSq P v).toReal) ∧
        (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityPos P b w v G H W σ y)
            + ENNReal.ofReal (-m.multiplierGap P w act v G H κ F M)
          ≤ ENNReal.ofReal (m.multiplierGap P w act v G H κ F M)
            + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityNeg P b w v G H W σ y :=
  multiplier_density_proved m P b w Γ W act hm hb hW hWp hWdiv hWdecay hwb hactm hactp hact2

/-- **The gain of a mode of high azimuthal order.** Let `(v, G, H, g)` be a perturbation
(`IsPerturbation`) and `ι = (j, n)` a mode with the time frequency `j` and the azimuthal order
`n`, `|n| ≥ 2`. Then at almost every point `(σ, y)` of time and space
`(|n| − 1)²/r² · |v_ι|² ≤ |(∇v)_ι|²` and `(|n| − 2)²/r² · |(∇v)_ι|² ≤ |(∇²v)_ι|²`.
Here `r` is the distance of `y` to the third axis (`cylRadius`), and `v_ι`, `(∇v)_ι`, `(∇²v)_ι`
are the modes `ι` of `v`, `G` and `H` (`modeVel`, `modeGrad`, `modeSecondDeriv`): averages over
one period of time and over the rotations about the third axis, against
`exp(−i(2πjτ + nφ))`, with the field turned back by the rotation. `|·|²` is the sum of the
squared moduli of the components (`cnormSq`).

This holds for every perturbation and every such mode. It matters because these are the two
hypotheses of `azimuthalDensity_nonneg`, which shows that a quadratic form
`θ x₂² + A x₁² + B x₀² − C x₁ x₀` in three amplitudes is nonnegative under conditions that use
the factors `1/r²`. Statement file: `CoerciveChallenge.lean`. Proof:
`mode_azimuthal_gain_proved` of the library. -/
theorem mode_azimuthal_gain (Γ : Set Symmetry) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) (ι : ℤ × ℤ) (hk : 2 ≤ |ι.2|) :
    ∀ᵐ z : ℝ × Space,
      ((|ι.2| : ℝ) - 1) ^ 2 / cylRadius z.2 ^ 2 * cnormSq (modeVel ι v z.1 z.2)
          ≤ cnormSq (modeGrad ι G z.1 z.2) ∧
        ((|ι.2| : ℝ) - 2) ^ 2 / cylRadius z.2 ^ 2 * cnormSq (modeGrad ι G z.1 z.2)
          ≤ cnormSq (modeSecondDeriv ι H z.1 z.2) :=
  mode_azimuthal_gain_proved P Γ v G H g hv ι hk

/-- **The stretching term, averaged, is bounded below mode by mode.** Let `W` be a profile that
is twice continuously differentiable in `(σ, y)` and divergence-free, let the bounds `b` be
valid for `W` with the weights `m` (`FlowBounds.IsValid`), and let the length function `m.len`
be positive. Then for every perturbation `(v, G, H, g)` (`IsPerturbation`) and almost every
point `y` of space,
`−∫₀¹ ∫₀^{2π} S(σ, R_φ y) dφ dσ ≤ 2π ∑_ι max(q_ι(y), 0)`.
Here `S` is the stretching term of `W` and the perturbation (`stretchForm`), `R_φ` is the
rotation by the angle `φ` about the third axis (`axialRot`), and `q_ι` is the charge of the
mode `ι` (`stretchCharge`, taken at `σ = 0`): an expression of second degree in the amplitudes
of the mode `ι` of `v` and of `G`, with coefficients from `b` and `m.len`. Both sides are
written in `[0, ∞]`, so the left side is the positive part of the expression above.

This holds for every such profile and every perturbation. It matters because the stretching
term is the one term of the density that is not a sum over modes (`densityPos`, `densityNeg`).
Statement file: `CoerciveChallenge.lean`. Proof: `stretch_mean_bound_proved` of the library. -/
theorem stretch_mean_bound (Γ : Set Symmetry) (W : ℝ → Space → Space) (hb : b.IsValid m W)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hlen : ∀ y, 0 < m.len y) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) :
    ∀ᵐ y : Space,
      ENNReal.ofReal (-∫ σ in Set.Icc (0 : ℝ) 1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          stretchForm W v G σ (axialRot φ y))
        ≤ ENNReal.ofReal (2 * Real.pi) * ∑' ι : ℤ × ℤ, ENNReal.ofReal (m.stretchCharge b v G ι 0 y) :=
  stretch_mean_bound_proved m P b Γ W hb hW hWdiv hlen v G H g hv

/-- **From a lower bound of the density to the multiplier inequality.** Let `d` be the data of
a certificate (`CertificateData`; `IsCertificate d` is not assumed). Assume of `d`:
* the radii of the box are nonnegative;
* the profile is twice continuously differentiable in the parameter, `σ` and `y`, and of period
  one in `σ`; on the box it is divergence-free with `‖∇ʲW‖ ≤ d.decay/(1 + |y|)^(j+1)`, `j ≤ 2`;
* the weight function is at most `d.weightMax`;
* the auxiliary fields are measurable, of period one and square integrable over a period.

For each parameter `p` let `m p` be weights and `b p` bounds. Assume that on the box they have
the same constants `c` and `cμ`, that `m p` is admissible for the period `d.period p` and the
weight function of `d` (`IsAdmissible`), and that `b p` is valid for the profile `d.profile p`
(`FlowBounds.IsValid`). Let `t ≥ 0` and `K ≥ 0`. Assume last (`hrest`) that for every parameter
of the box, every perturbation `v`, all `κ`, every right-hand side `F` as in
`multiplier_density` and every multiplier field `M`, the negative parts of the density have a
finite integral and
`∫₀¹∫ ρ dy dσ ≥ c ∑ᵢ κᵢ² − ∑ᵢ κᵢ ⟨actᵢ, M⟩ − c K² ‖F‖_B² − t |ℓ(∇v)|²`.
Here `‖F‖_B` is the `L²` norm over a period on the ball of radius `d.ballRadius`
(`periodBallNorm`), and `ℓ(∇v)` is the vector of the pairings of `∇v` with the pinning fields
(`pinValue`).

Then `MultiplierInequality d c cμ t a K` holds with
`a = √((1 + epsSup + epsGradSup/√w₀)²/c + ratio/cμ)`, `w₀ = d.weight`: for every such `v`, `κ`
and `F` there are a field `M` and a number `n ≥ 0` with `‖M‖ ≤ a √(c E + cμ n²)` and
`c (E + ∑ᵢ κᵢ²) + cμ n² ≤ ⟨F, M⟩ + c K² ‖F‖_B² + t |ℓ(∇v)|²`.

This is an implication, for all data, weights and bounds. The lower bound of the density is
still a hypothesis about every perturbation. It matters because
`coerciveClause_of_multiplierInequality` turns the multiplier inequality into the coercive
estimate of a certificate, the field `coercive` of `IsCertificate`, when `a/√c ≤ d.coerciveL2`,
`K ≤ d.coerciveBall` and `√(t/c) ≤ d.coercivePin`. The statement file `CoerciveChallenge.lean`
derives this theorem from `multiplier_density`. Proof: `multiplierInequality_of_density_proved`
of the library, which rests on the same density inequality. -/
theorem multiplierInequality_of_density {k : ℕ} {d : CertificateData k}
    (hrad : ∀ i, 0 ≤ d.radius i)
    (hsmooth : ContDiff ℝ 2 (fun q : (Fin k → ℝ) × ℝ × Space => d.profile q.1 q.2.1 q.2.2))
    (hper : ∀ p, IsTimePeriodic (d.profile p))
    (hdiv : ∀ p ∈ d.box, ∀ σ y, divergenceAt (d.profile p σ) y = 0)
    (hdecay : ∀ p ∈ d.box, ∀ σ y, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (d.profile p σ) y‖ ≤ d.decay / (1 + ‖y‖) ^ (j + 1))
    (hwup : ∀ y, d.weightFn y ≤ d.weightMax)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.actuator i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (d.actuator i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) < ⊤)
    {C : Type} (m : (Fin k → ℝ) → ModeWeights C) (b : (Fin k → ℝ) → FlowBounds C)
    {c cμ t K epsSup epsGradSup ratio : ℝ}
    (hc : ∀ p ∈ d.box, (m p).c = c) (hcμ : ∀ p ∈ d.box, (m p).cμ = cμ) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hm : ∀ p ∈ d.box, (m p).IsAdmissible (d.period p) (b p) d.weightFn d.weight epsSup epsGradSup ratio)
    (hb : ∀ p ∈ d.box, (b p).IsValid (m p) (d.profile p))
    (hrest : ∀ p ∈ d.box, ∀ v G H g, IsPerturbation d.symmetries (d.period p) v G H g →
      ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
        AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
        periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
        IsRightSide (d.profile p) d.actuator κ v G g F →
        ∀ M, (m p).IsMultiplierField v G H M →
          (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
              (m p).densityNeg (d.period p) (b p) d.weightFn v G H (d.profile p) σ y) < ⊤ ∧
          ENNReal.ofReal (c * ∑ i, κ i ^ 2 - ∑ i, κ i * periodPairing (d.actuator i) M
              - c * K ^ 2 * periodBallNorm d.ballRadius F ^ 2
              - t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2)
            + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
              (m p).densityNeg (d.period p) (b p) d.weightFn v G H (d.profile p) σ y
          ≤ (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
              (m p).densityPos (d.period p) (b p) d.weightFn v G H (d.profile p) σ y)
            + ENNReal.ofReal (-(c * ∑ i, κ i ^ 2 - ∑ i, κ i * periodPairing (d.actuator i) M
              - c * K ^ 2 * periodBallNorm d.ballRadius F ^ 2
              - t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2))) :
    MultiplierInequality d c cμ t
      (Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt d.weight) ^ 2 / c + ratio / cμ)) K :=
  multiplierInequality_of_density_proved hrad hsmooth hper hdiv hdecay hwup hactm hactp hact2 m b hc hcμ ht hK hm hb hrest

end ModeWeights

namespace PieceWeights

variable {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
  (w : Space → ℝ)

/-- **The density inequality for weights defined piece by piece.** This is the statement of
`ModeWeights.multiplier_density` for weights `m` of a second kind (`PieceWeights`: finitely many
pieces, each with a set of modes, a rate of rotation of its frame and a weight function), with
bounds `h` on the harmonics of the profile (`HarmonicBounds`) in place of the flow bounds.

Let `W` be a profile that is twice continuously differentiable in `(σ, y)`, of period one in
`σ` and divergence-free, with `‖∇ʲW(σ, y)‖ ≤ D/(1 + |y|)^(j+1)` for `j ≤ 2`. Assume that the
weights are admissible for `W` (`IsAdmissible`, which here contains the bounds on the harmonics
of `W`), that `w` is bounded above, and that the auxiliary fields are measurable, of period one
and square integrable over a period. Then for every perturbation `(v, G, H, g)`, all `κ` and
every right-hand side `F` as in `ModeWeights.multiplier_density` there is a multiplier field `M`
(`IsMultiplierField`) such that `N = m.seminormSq P v` is finite,
`‖M‖ ≤ √((1 + epsSup + epsGradSup/√w₀)²/c + ratio/cμ) √(c E + cμ N)` and
`∫₀¹∫ ρ dy dσ ≤ ⟨F, M⟩ − c E − cμ N − ∑ᵢ κᵢ ⟨actᵢ, M⟩`, with the density `ρ` of the pieces
(`densityPos`, `densityNeg`). The last inequality is written in `[0, ∞]` as there.

This holds for all such weights, profiles and perturbations. It matters because the cell
system carries weights of this kind. Statement file: `CoerciveChallenge.lean`. Proof:
`piece_multiplier_density_proved` of the library. -/
theorem piece_multiplier_density {k : ℕ} (Γ : Set Symmetry) (W : ℝ → Space → Space)
    (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) :
    ∀ v G H g, IsPerturbation Γ P v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide W act κ v G g F →
      ∃ M, m.IsMultiplierField v G H M ∧
        m.seminormSq P v < ⊤ ∧
        periodNorm M ≤ Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt w₀) ^ 2 / m.c + ratio / m.cμ)
          * Real.sqrt (m.c * weightedEnergy w G H + m.cμ * (m.seminormSq P v).toReal) ∧
        (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityPos P h w v G H W σ y)
            + ENNReal.ofReal (-m.multiplierGap P w act v G H κ F M)
          ≤ ENNReal.ofReal (m.multiplierGap P w act v G H κ F M)
            + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityNeg P h w v G H W σ y :=
  piece_multiplier_density_proved m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2

/-- **From a lower bound of the density to the multiplier inequality, for weights defined piece
by piece.** This is the statement of `ModeWeights.multiplierInequality_of_density` for weights
`m p` of the kind `PieceWeights` and bounds `hs p` on the harmonics of the profile. Let `d` be
the data of a certificate (`CertificateData`; `IsCertificate d` is not assumed), with the same
conditions on the radii, the profile, the weight function and the auxiliary fields as there.
Assume that on the box the weights have the same constants `c` and `cμ` and are admissible for
the period `d.period p`, the weight function of `d` and the profile `d.profile p`
(`IsAdmissible`). Let `t ≥ 0` and `K ≥ 0`, and assume (`hrest`) that for every parameter of the
box, every perturbation, all `κ`, every right-hand side `F` and every multiplier field `M` the
negative parts of the density have a finite integral and
`∫₀¹∫ ρ dy dσ ≥ c ∑ᵢ κᵢ² − ∑ᵢ κᵢ ⟨actᵢ, M⟩ − c K² ‖F‖_B² − t |ℓ(∇v)|²`.
Then `MultiplierInequality d c cμ t a K` holds with
`a = √((1 + epsSup + epsGradSup/√w₀)²/c + ratio/cμ)`, `w₀ = d.weight`.

This is an implication, for all data and weights. The lower bound of the density is still a
hypothesis about every perturbation. With `coerciveClause_of_multiplierInequality` the
conclusion gives the coercive estimate of a certificate. The statement file
`CoerciveChallenge.lean` derives this theorem from `piece_multiplier_density`. Proof:
`multiplierInequality_of_pieceDensity_proved` of the library, which rests on the same density
inequality. -/
theorem multiplierInequality_of_pieceDensity {k : ℕ} {d : CertificateData k}
    (hrad : ∀ i, 0 ≤ d.radius i)
    (hsmooth : ContDiff ℝ 2 (fun q : (Fin k → ℝ) × ℝ × Space => d.profile q.1 q.2.1 q.2.2))
    (hper : ∀ p, IsTimePeriodic (d.profile p))
    (hdiv : ∀ p ∈ d.box, ∀ σ y, divergenceAt (d.profile p σ) y = 0)
    (hdecay : ∀ p ∈ d.box, ∀ σ y, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (d.profile p σ) y‖ ≤ d.decay / (1 + ‖y‖) ^ (j + 1))
    (hwup : ∀ y, d.weightFn y ≤ d.weightMax)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.actuator i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (d.actuator i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) < ⊤)
    {C : Type} {nE nM : ℕ} (m : (Fin k → ℝ) → PieceWeights C nE nM)
    (hs : (Fin k → ℝ) → HarmonicBounds)
    {c cμ t K epsSup epsGradSup ratio : ℝ}
    (hc : ∀ p ∈ d.box, (m p).c = c) (hcμ : ∀ p ∈ d.box, (m p).cμ = cμ) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hm : ∀ p ∈ d.box, (m p).IsAdmissible (d.period p) (hs p) d.weightFn (d.profile p)
      d.weight epsSup epsGradSup ratio)
    (hrest : ∀ p ∈ d.box, ∀ v G H g, IsPerturbation d.symmetries (d.period p) v G H g →
      ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
        AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
        periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
        IsRightSide (d.profile p) d.actuator κ v G g F →
        ∀ M, (m p).IsMultiplierField v G H M →
          (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
              (m p).densityNeg (d.period p) (hs p) d.weightFn v G H (d.profile p) σ y) < ⊤ ∧
          ENNReal.ofReal (c * ∑ i, κ i ^ 2 - ∑ i, κ i * periodPairing (d.actuator i) M
              - c * K ^ 2 * periodBallNorm d.ballRadius F ^ 2
              - t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2)
            + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
              (m p).densityNeg (d.period p) (hs p) d.weightFn v G H (d.profile p) σ y
          ≤ (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
              (m p).densityPos (d.period p) (hs p) d.weightFn v G H (d.profile p) σ y)
            + ENNReal.ofReal (-(c * ∑ i, κ i ^ 2 - ∑ i, κ i * periodPairing (d.actuator i) M
              - c * K ^ 2 * periodBallNorm d.ballRadius F ^ 2
              - t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2))) :
    MultiplierInequality d c cμ t
      (Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt d.weight) ^ 2 / c + ratio / cμ)) K :=
  multiplierInequality_of_pieceDensity_proved hrad hsmooth hper hdiv hdecay hwup hactm hactp hact2 m hs hc hcμ ht hK hm hrest

end PieceWeights

end

section

open scoped ContDiff ENNReal
open MeasureTheory

/-- **An extended certificate can be brought to the multiplier weight one.** If `d` satisfies
the conditions of an extended certificate (`IsExtendedCertificate d`), then so does
`d.withUnitWeight`. These are the data `d` with the auxiliary fields divided by the multiplier
weight `ω`, the multipliers multiplied by `ω`, the multiplier weight set to one, and the bound
of the auxiliary fields, the frame matrix and the stiff norm divided by `ω`. This holds for all
data `d`. It is an auxiliary fact: the proof of `extended_certificate_orbit` begins with this
change. Statement file: `ExtendedCertificateChallenge.lean`. Proof:
`Cert.extendedUnitWeightHolds` of the library. -/
theorem isExtendedCertificate_withUnitWeight {k : ℕ} {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) : IsExtendedCertificate d.withUnitWeight :=
  Cert.extendedUnitWeightHolds hd

/-- **An extended certificate can be brought to a model equal to the approximate profile.** If
`d` satisfies the conditions of an extended certificate (`IsExtendedCertificate d`), then so
does `d.atProfile`. These are the data `d` with the model profile replaced by the approximate
profile, the gap size and the form shift set to zero, the bound of the model form replaced by
`d.formBound`, and the constants `coerciveL2`, `coercivePin`, `rowBound` and the bounds of the
defect on the rows divided by `1 − ϑ`, the row weights by `(1 − ϑ)²`. Here
`ϑ = (coerciveL2 + rowBound) · gapSize` is the transfer loss of `d`. This holds for all data
`d`. It is an auxiliary fact: the proof of `extended_certificate_orbit` makes this change after
that of `isExtendedCertificate_withUnitWeight`, so that the fixed point argument is made for
the normal form only. Statement file: `ExtendedCertificateChallenge.lean`. Proof:
`Cert.extendedAtProfileHolds` of the library. -/
theorem isExtendedCertificate_atProfile {k : ℕ} {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) : IsExtendedCertificate d.atProfile :=
  Cert.extendedAtProfileHolds hd

/-- **An extended certificate gives a weak profile.** If an extended certificate exists
(`ExtendedCertificateHypothesis`: a number `k` and data `ExtendedCertificateData k` with the
conditions `IsExtendedCertificate`; a hypothesis which Lean does not prove), then a weak
profile exists (`WeakPeriodicSimilarityProfileExists`).

This is the second form of a certificate. It differs from the form of `certificate_orbit` in
these points. The approximate profile is once continuously differentiable with a weak second
derivative, and in place of its pressure there is a field that is orthogonal to the
divergence-free test fields. The parameters range over a box in some coordinates and a ball in
the others. The coercive estimate is made about a model profile near the approximate profile,
and it has pairings of the right-hand side with finitely many orthonormal fields in place of
its norm on a ball. Conditions on adjoint fields and a frame matrix replace the slope
conditions. Six of the conditions are estimates for all fields of a class: four for every
perturbation and two for every stationary field.

This is an implication, for all extended certificates. The conclusion is that a weak profile
exists and no more: the statement does not say that it is near the approximate profile, nor
that it is smooth. As in `certificate_orbit`, the condition `nontrivial` excludes the zero
profile. Statement file: `ExtendedCertificateChallenge.lean`.

It matters because this is the form that a cell system contains
(`CellLayerSystem.extendedCertificate_of_cell_system_condition`), and because the authors say
that it is the form that corresponds to the certificate of the paper and asks at least as
much. They compared the two definitions by reading. The comparison is not a formal statement.

Proof: `extended_certificate_orbit_proved` of the library. Its assembly
`Cert.extended_certificate_orbit_of_nodes` first brings the data to the normal form of
`isExtendedCertificate_withUnitWeight` and `isExtendedCertificate_atProfile`. Then it uses the
statement for the normal form (`Cert.ExtendedNormalOrbitHolds`), which is obtained by a fixed
point argument of the same plan as in `certificate_orbit`. -/
theorem extended_certificate_orbit (h : ExtendedCertificateHypothesis) :
    WeakPeriodicSimilarityProfileExists :=
  extended_certificate_orbit_proved h

end

section

open scoped ContDiff ENNReal
open MeasureTheory

namespace CoerciveWeak

variable {k : ℕ}
open PieceWeights

/-- **A weak second derivative is symmetric.** Let `W` be a profile with a weak second
derivative `HW` in the sense of `IsWeakSecondDerivState W HW D`: `W` is continuously
differentiable in `(σ, y)`, of period one in `σ` and divergence-free; `HW` is measurable, of
period one in `σ`, and at every `σ` it is the weak derivative in `y` of the gradient of
`W(σ, ·)`; and `|W| ≤ D/(1 + |y|)`, `‖∇W‖ ≤ D/(1 + |y|)²`, `‖HW‖ ≤ D/(1 + |y|)³`. Then at every
time `σ`, for almost every `y`, `HW(σ, y)(a, b) = HW(σ, y)(b, a)` for all vectors `a` and `b`.
This holds for all such `W`, `HW` and `D`. It is an auxiliary fact of the statement file on
the coercive estimate of an extended certificate, `ExtendedCoerciveChallenge.lean`. Proof:
`weakSecondDerivSymmetricHolds_proof` of the library. -/
theorem IsWeakSecondDerivState.secondDeriv_symm {W : ℝ → Space → Space}
    {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {D : ℝ} (hW : IsWeakSecondDerivState W HW D) (σ : ℝ) :
    ∀ᵐ y, ∀ a b : Space, HW σ y a b = HW σ y b a :=
  weakSecondDerivSymmetricHolds_proof hW σ

/-- **The derivative of the vorticity is a linear function of the second derivative.** Let `W`
be twice continuously differentiable in `(σ, y)`. Then at every `(σ, y)` the linear map
`vortGradMap` of the second derivative `∇²W(σ, y)` (`secondDerivField`) is the derivative at
`y` of the vorticity `curl W(σ, ·)`, which is `curlVec` of the gradient. This holds for all
such `W`. It is an auxiliary fact. With it, the condition on the gradient of the vorticity in
`IsAdmissibleWeak`, which is stated with `vortGradMap` of a weak second derivative, is the
condition of `PieceWeights.IsAdmissible` when the second derivative is that of a profile with
two continuous derivatives. Statement file: `ExtendedCoerciveChallenge.lean`. Proof:
`vortGradMapSecondDerivFieldHolds_proof` of the library. -/
theorem vortGradMap_secondDerivField (W : ℝ → Space → Space)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (σ : ℝ) (y : Space) :
    vortGradMap (secondDerivField W σ y) = fderiv ℝ (fun x => curlVec (fderiv ℝ (W σ) x)) y :=
  vortGradMapSecondDerivFieldHolds_proof W hW σ y

/-- **The density inequality with a weak second derivative.** The statement is the proposition
`PieceMultiplierDensityWeakHolds`. It is the statement of
`PieceWeights.piece_multiplier_density` for a profile `W` that is only once continuously
differentiable, with a weak second derivative `HW` (`IsWeakSecondDerivState W HW D`), and for
weights that are admissible in the corresponding sense (`IsAdmissibleWeak`). For every
perturbation, all `κ` and every right-hand side `F` as there, there is a multiplier field `M`
with the same bound of its norm and the same inequality for the density, in which the
stretching term is computed with `HW` (`stretchFormWith`, `densityPosWith`, `densityNegWith`).
This holds for all such weights, profiles and perturbations.

It matters because the approximate profile of an extended certificate has a weak second
derivative only, and `extendedCoerciveClause_of_pieceData` rests on this statement. The authors
note that the paper states this inequality and that its proof is in the formalization only.
Statement file: `ExtendedCoerciveChallenge.lean`. Proof:
`pieceMultiplierDensityWeakHolds_proof` of the library. -/
theorem pieceMultiplierDensityWeak : PieceMultiplierDensityWeakHolds :=
  pieceMultiplierDensityWeakHolds_proof

/-- **The coercive estimate of an extended certificate from weights defined piece by piece.**
Let `d` be the data of an extended certificate (`ExtendedCertificateData`;
`IsExtendedCertificate d` is not assumed). Assume:
* the radii `d.radius j` are nonnegative for `j` in `d.adjointSet`, and the weight function is
  at most `d.weightMax`;
* the auxiliary fields are measurable and of period one, with `∑ᵢ ‖actᵢ‖² ≤ d.actuatorBound²`;
* at every parameter `q` of `d.params` the model profile `d.model q` has a weak second
  derivative `HW q` (`IsWeakSecondDerivState`);
* the weights `m q` have the same constants `c` and `cμ` on `d.params` and are admissible in
  the weak sense for `d.model q` and `HW q` (`IsAdmissibleWeak`), and `t ≥ 0`;
* the remainder condition `RowRestClause d m hs HW c t`: for every perturbation, all `κ`, every
  right-hand side `F` and every multiplier field `M`, the negative parts of the density have a
  finite integral and
  `∫₀¹∫ ρ dy dσ ≥ c ω² ∑ᵢ κᵢ² − ∑ᵢ κᵢ ⟨actᵢ, M⟩ − c [F]² − t |ℓ(∇v)|²`, with the multiplier
  weight `ω` and the row seminorm `[F]` of `F` (`d.rows`);
* `√((1 + epsSup + epsGradSup/√w₀)²/c + ratio/cμ)/√c ≤ d.coerciveL2` with `w₀ = d.weight`, and
  `√(t/c) ≤ d.coercivePin`.

Then the coercive estimate of an extended certificate holds (`ExtendedCoerciveClause d`, the
field `coercive` of `IsExtendedCertificate`): for every parameter of `d.params`, every
perturbation `v`, all `κ` and every right-hand side `F` of the equations linearized about the
model profile, `√(E + ω² ∑ᵢ κᵢ²) ≤ d.coerciveL2 ‖F‖ + [F] + d.coercivePin |ℓ(∇v)|`.

This is an implication, for all data and weights. The remainder condition is still a
hypothesis about every perturbation. It matters because it reduces the coercive estimate to
admissible weights and a lower bound of a density. The statement file
`ExtendedCoerciveChallenge.lean` derives this theorem from `pieceMultiplierDensityWeak`. Proof:
`extendedCoerciveClause_of_pieceData_proved` of the library, which rests on the same
statement. -/
theorem extendedCoerciveClause_of_pieceData {d : ExtendedCertificateData k}
    (hrad : ∀ j ∈ d.adjointSet, 0 ≤ d.radius j)
    (hwup : ∀ y, d.weightFn y ≤ d.weightMax)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.actuator i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (d.actuator i))
    (hnorm : ∑ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) ≤
      ENNReal.ofReal (d.actuatorBound ^ 2))
    (HW : (Fin k → ℝ) → ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : (Fin k → ℝ) → ℝ)
    (hmodel : ∀ q ∈ d.params, IsWeakSecondDerivState (d.model q) (HW q) (D q))
    {C : Type} {nE nM : ℕ} (m : (Fin k → ℝ) → PieceWeights C nE nM)
    (hs : (Fin k → ℝ) → HarmonicBounds)
    {c cμ t epsSup epsGradSup ratio : ℝ}
    (hc : ∀ q ∈ d.params, (m q).c = c) (hcμ : ∀ q ∈ d.params, (m q).cμ = cμ) (ht : 0 ≤ t)
    (hm : ∀ q ∈ d.params, IsAdmissibleWeak (m q) (d.period q) (hs q) d.weightFn (d.model q) (HW q)
      d.weight epsSup epsGradSup ratio)
    (hrest : RowRestClause d m hs HW c t)
    (hL2 : Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt d.weight) ^ 2 / c + ratio / cμ)
      / Real.sqrt c ≤ d.coerciveL2)
    (hPin : Real.sqrt (t / c) ≤ d.coercivePin) :
    ExtendedCoerciveClause d :=
  extendedCoerciveClause_of_pieceData_proved hrad hwup hactm hactp hnorm HW D hmodel m hs hc hcμ ht hm hrest hL2 hPin

end CoerciveWeak

end

section

open scoped ContDiff ENNReal
open MeasureTheory Matrix

namespace SteadyCert

/-- **Fractional dissipation: a certificate gives a rotating profile.** Let `1 < α < 5/4`. If a
fractional certificate exists (`FracCertificateHypothesis α`: numbers `k`, `N` and data
`FracCertData k N` with the conditions `IsFracCert α`; a hypothesis which Lean does not prove),
then a rotating profile exists (`RotatingFractionalProfileExists α`), the hypothesis of
`fractional_breakdown_on_space` and `fractional_breakdown_on_torus`. The data of a fractional
certificate do not depend on time. This is an implication, for all `α` of the range and all
fractional certificates. Statement file: `FractionalCertificateChallenge.lean`.

Proof: `fracCertificate_profile_proved` of the library, in two steps. A certificate gives a
weak rotating profile (`CertificateWeakProfileStatement`), and a weak rotating profile gives a
rotating profile (`FracCert.WeakToProfileStatement`). -/
theorem fracCertificate_profile (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4) (h : FracCertificateHypothesis α) :
    RotatingFractionalProfileExists α :=
  fracCertificate_profile_proved α hα₁ hα₂ h

end SteadyCert

end

/-- **From a certificate to breakdown on `ℝ³`.** If a certificate exists
(`CertificateHypothesis`, a hypothesis which Lean does not prove), then `BreakdownOnSpace`
holds. This is an implication, for all certificates. No statement file states it: it is a
consequence that this module adds. Proof: a certificate gives a weak profile
(`certificate_orbit`), and a weak profile gives the statement (`breakdown_on_space_of_weak`).
`NavierStokes.Unforced.breakdown_of_certificate` has the statement on the torus as well. -/
theorem certificate_breakdown_on_space (h : CertificateHypothesis) : BreakdownOnSpace :=
  breakdown_on_space_of_weak (certificate_orbit h)

/-- **From an extended certificate to breakdown on `ℝ³`.** If an extended certificate exists
(`ExtendedCertificateHypothesis`, a hypothesis which Lean does not prove), then
`BreakdownOnSpace` holds. This is an implication, for all extended certificates. No statement
file states it: it is a consequence that this module adds. Proof: an extended certificate gives
a weak profile (`extended_certificate_orbit`), and a weak profile gives the statement
(`breakdown_on_space_of_weak`). `NavierStokes.Unforced.breakdown_of_extendedCertificate` has
the statement on the torus as well. -/
theorem extended_certificate_breakdown_on_space (h : ExtendedCertificateHypothesis) : BreakdownOnSpace :=
  breakdown_on_space_of_weak (extended_certificate_orbit h)

/-- **Fractional dissipation: from a certificate to breakdown on `ℝ³` and on the torus.** Let
`1 < α < 5/4`. If a fractional certificate exists (`SteadyCert.FracCertificateHypothesis α`, a
hypothesis which Lean does not prove), then `FractionalBreakdownOnSpace α` and
`FractionalBreakdownOnTorus α` both hold. This is an implication, for all `α` of the range and
all fractional certificates. No statement file states it: it is a consequence that this module
adds. Proof: the certificate gives a rotating profile (`SteadyCert.fracCertificate_profile`),
and the profile gives the two statements (`fractional_breakdown_on_space`,
`fractional_breakdown_on_torus`). -/
theorem fractional_certificate_breakdown (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    (h : SteadyCert.FracCertificateHypothesis α) :
    FractionalBreakdownOnSpace α ∧ FractionalBreakdownOnTorus α :=
  ⟨fractional_breakdown_on_space α hα₁ hα₂ (SteadyCert.fracCertificate_profile α hα₁ hα₂ h),
    fractional_breakdown_on_torus α hα₁ hα₂ (SteadyCert.fracCertificate_profile α hα₁ hα₂ h)⟩

section

open scoped ContDiff ENNReal
open MeasureTheory Matrix Polynomial

namespace CellCert

namespace CellSystem

open SteadyCert Assembly Reduction GivenFields GivenModel Exterior Spectral CellAnalysis CellCoordinates CellFormula
open _root_.Breakdown.CellCert.Finite

/-- **Fractional dissipation: from a cell system to breakdown, for `α = 501/500`.** Let data of
seven kinds be given: cell data `c`, which extend the data of a fractional certificate, profile
data `D`, auxiliary data `A`, a cell mesh `M`, model data `MD`, row data `RD` and cell system
data `X`. If they satisfy `CellSystemCondition c D A M MD RD X` (twelve conditions; a
hypothesis which Lean does not prove), then `FractionalBreakdownOnSpace (501 / 500)` and
`FractionalBreakdownOnTorus (501 / 500)` hold. These are the conclusions of
`fractional_breakdown_on_space` and `fractional_breakdown_on_torus` for the one exponent
`α = 501/500`. This is an implication, for all such data. The package has no such data.
Statement files: `FractionalCellSystemChallenge.lean`, which has the definitions in one file for
reading, and `FractionalCellSystemTheorems.lean`, which states the theorem on the definitions of
the library and is the file that Comparator compares. Proof:
`Breakdown.CellCert.FinalCellSystem.fractional_breakdown_of_cell_system_of_parts` of the library. -/
theorem fractional_breakdown_of_cell_system {k N : ℕ} (c : FracCellData k N) (D : ProfileData k) (A : AuxData k)
    (M : CellMesh) (MD : ModelData M k) (RD : RowData M N) (X : CellSystemData k N M)
    (h : CellSystemCondition c D A M MD RD X) :
    FractionalBreakdownOnSpace (501 / 500) ∧ FractionalBreakdownOnTorus (501 / 500) :=
  Breakdown.CellCert.FinalCellSystem.fractional_breakdown_of_cell_system_of_parts c D A M MD RD X h

end CellSystem

end CellCert

end

section

open scoped ContDiff ENNReal
open MeasureTheory Breakdown.CertCell Breakdown.CertCell.GivenShape

namespace CellLayerSystem

/-- **From a cell system to breakdown on `ℝ³`.** Let data of seven kinds be given: cell layer
data `D`, which contain the data `D.cert` of an extended certificate, instance data `X`, a cell
calculus entry `R`, a tree entry `T`, cell layer entries `Y`, coercive numbers `N` and
reduction entries `B`. If they satisfy `CellSystemCondition D X R T Y N B` (fifteen conditions;
a hypothesis which Lean does not prove), then `BreakdownOnSpace` holds. This is an implication,
for all such data. The package has no such data. Statement files: `CellLayerChallenge.lean`,
which has the definitions in one file for reading, and `CellLayerTheorems.lean`, which states
the theorem on the definitions of the library.

It matters because this is the hypothesis in the form that is nearest to a computation: its
conditions are about finitely many functions and numbers on a mesh of cells. The authors say
that the certificate of the paper consists of data of this form, and that its conditions were
verified by a computation with interval arithmetic outside Lean.

Proof: `spaceBreakdown_of_cell_system_condition` of the library. The cell system contains an
extended certificate (`extendedCertificate_of_cell_system_condition`), an extended certificate
gives a weak profile (`extended_certificate_orbit_proved`), and a weak profile gives the
statement (`breakdownOnSpace_of_weak`). -/
theorem breakdownOnSpace_of_cell_system_condition {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k)
    (h : CellSystemCondition D X R T Y N B) : BreakdownOnSpace :=
  spaceBreakdown_of_cell_system_condition D X R T Y N B h

/-- **From a cell system to breakdown on the torus.** For the data of
`breakdownOnSpace_of_cell_system_condition`: if `CellSystemCondition D X R T Y N B` holds (a
hypothesis which Lean does not prove), then `BreakdownOnTorus` holds. This is an implication,
for all such data. Statement files: `CellLayerChallenge.lean` and `CellLayerTheorems.lean`.
Proof: `torusBreakdown_of_cell_system_condition` of the library. The cell
system contains an extended certificate, which gives a weak profile. A weak profile gives the
statement on the torus (`FarField.breakdownOnTorus_of_weak`), through a profile
(`FarField.periodicLerayProfileExists_of_weak`). -/
theorem breakdownOnTorus_of_cell_system_condition {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k)
    (h : CellSystemCondition D X R T Y N B) : BreakdownOnTorus :=
  torusBreakdown_of_cell_system_condition D X R T Y N B h

/-- **From a cell system to both conclusions.** For the data of
`breakdownOnSpace_of_cell_system_condition`: if `CellSystemCondition D X R T Y N B` holds (a
hypothesis which Lean does not prove), then `BreakdownOnSpace` and `BreakdownOnTorus` both
hold. This is an implication, for all such data. Statement files: `CellLayerChallenge.lean`
and `CellLayerTheorems.lean`.

It matters because it joins the form of the hypothesis that is nearest to a computation with
both conclusions. `NavierStokes.Unforced.clay_of_cellSystem` derives from the same hypothesis
the Clay alternatives (C) and (D) in the form of level 7, with the zero force.

Proof: `spaceAndTorusBreakdown_of_cell_system_condition` of the library, which puts the two
statements above together. `NavierStokes.Unforced.Relations` derives the statement again
through the extended certificate and the chain of `NavierStokes.Unforced.Outline`. -/
theorem breakdownOnSpaceAndTorus_of_cell_system_condition {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k)
    (h : CellSystemCondition D X R T Y N B) :
    BreakdownOnSpace ∧ BreakdownOnTorus :=
  spaceAndTorusBreakdown_of_cell_system_condition D X R T Y N B h

end CellLayerSystem

end

end Breakdown
