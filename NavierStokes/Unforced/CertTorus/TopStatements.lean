/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.Defs
public import NavierStokes.Unforced.Defs
public import NavierStokes.Unforced.Weak.Main
public import NavierStokes.Unforced.Torus.Main
public import PDE.Analysis.Complex.Definitions

/-!
# From a weak profile to a profile and to the torus statement, given three statements

A weak profile gives an orbit, and three statements about orbits turn it into a profile with decay.
The main result is `Breakdown.FarField.periodicLerayProfileExists_of_weak_of_parts`: if
`SmoothFieldOfOrbit`, `IntegralEquationOfOrbit` and `FarFieldDecay` hold, then
`WeakPeriodicSimilarityProfileExists` implies `PeriodicSimilarityProfileExists`. The three
statements say that the orbit is the velocity of a smooth field with a pressure, that the field
satisfies `W = profileBilin W W`, and that a field with this equation decays.
`Breakdown.FarField.breakdownOnTorus_of_weak_of_parts` adds the torus statement `BreakdownOnTorus`,
and `NavierStokes.Unforced.CertTorus.Main` supplies the three statements.

## Motivation

The torus statement of the library needs a smooth profile with decay
(`Breakdown.PeriodicSimilarityProfileExists`), and a certificate gives only a weak profile. This
module composes the three statements of the folder that close the gap. It is the top of the
proof that a weak profile gives a profile, which gives the torus statement from a weak profile
and from a cell system (question `unforced`).

## The idea

A weak profile gives an orbit of the realization `Freq.realization` (the folder `Weak`). The
three statements are about such an orbit. `SmoothFieldOfOrbit`: the orbit is the velocity of a
smooth field `W` with a pressure `q` that solves the equations in self-similar variables, is
periodic up to the isometry, has bounded derivatives up to order three and tends to zero at
infinity. `IntegralEquationOfOrbit`: this field satisfies `W = profileBilin W W`, an integral
equation with the kernel `lerayKernel`. `FarFieldDecay`: a smooth field with the integral
equation has the decay `|∇ʲW| ≤ C/(1 + |y|)^{j+1}` for `j ≤ 2` and `|∇q| ≤ C/(1 + |y|)³`.
Together they give all conjuncts of a profile. The torus theorem for a profile then applies.

## Main results

* **all** `Breakdown.FarField.periodicLerayProfileExists_of_weak_of_parts`: assume
  `SmoothFieldOfOrbit`, `IntegralEquationOfOrbit` and `FarFieldDecay`. Then
  `WeakPeriodicSimilarityProfileExists` implies `PeriodicSimilarityProfileExists`.
* **all** `Breakdown.FarField.breakdownOnTorus_of_weak_of_parts`: under the same three
  hypotheses, `WeakPeriodicSimilarityProfileExists` implies `BreakdownOnTorus`.
* **all** `Breakdown.FarField.periodicLerayProfileExists_of_orbit`: under the same three
  hypotheses, if `Freq.realization` has an orbit for some period and some isometry, then
  `PeriodicSimilarityProfileExists` holds.
* **all** `Breakdown.FarField.periodicLerayProfileExists_of_regular`: a field with
  `IsRegularOrbitField W q P R` and `DecayBounds W q C` is a witness of
  `PeriodicSimilarityProfileExists`.
* **all** `Breakdown.FarField.isRegularOrbitField_of_smooth`: a smooth orbit field that
  satisfies `W s y = profileBilin W W s y` for all `s`, `y` is a regular orbit field.

## Relations

The three statements are defined in `NavierStokes.Unforced.CertTorus.Defs`. The orbit of a weak
profile is `Breakdown.WeakProfile.weakOrbitOfParts_holds`, and the torus statement from a
profile is `Breakdown.Periodic.breakdownOnTorus_of_profile` of
`NavierStokes.Unforced.Torus.Main`. The two main theorems are used by
`NavierStokes.Unforced.CertTorus.Main`, which supplies the three statements and proves
`Breakdown.FarField.periodicLerayProfileExists_of_weak` and
`Breakdown.FarField.breakdownOnTorus_of_weak`.

## What stays open

The three statements are hypotheses of this module. The weak profile is a hypothesis of every
theorem; in the library only a certificate gives one. The theorems do not say that the profile
they produce is the weak profile they start from.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.FarField

open Freq

/-- A smooth orbit field that satisfies `W s y = profileBilin W W s y` for all `s`, `y` is a regular
orbit field. -/
theorem isRegularOrbitField_of_smooth {W : ℝ → Space → Space} {q : ℝ → Space → ℝ} {P : ℝ}
    {R : Space ≃ₗᵢ[ℝ] Space} (h : IsSmoothOrbitField W q P R) (hI : ∀ s y, W s y = profileBilin W W s y) :
    IsRegularOrbitField W q P R :=
  { h with integral_eq := hI }

/-- A field with `IsRegularOrbitField W q P R` and `DecayBounds W q C` is a witness of
`PeriodicSimilarityProfileExists`. -/
theorem periodicLerayProfileExists_of_regular {W : ℝ → Space → Space} {q : ℝ → Space → ℝ} {P : ℝ}
    {R : Space ≃ₗᵢ[ℝ] Space} {C : ℝ} (h : IsRegularOrbitField W q P R) (hC : DecayBounds W q C) :
    PeriodicSimilarityProfileExists :=
  ⟨W, q, P, R, C, h.period_pos, h.smooth_field, h.smooth_pressure, h.residual, h.divergence, h.periodic,
    h.nonzero, fun s y j hj => hC.1 s y j hj, hC.2⟩

/-- If `SmoothFieldOfOrbit`, `IntegralEquationOfOrbit` and `FarFieldDecay` hold, an orbit of
`Freq.realization` gives `PeriodicSimilarityProfileExists`. The orbit is a curve `w : ℝ → X` with
`realization.F.IsOrbit (realization.rot R) w P` for some period `P` and some linear isometry `R`. -/
theorem periodicLerayProfileExists_of_orbit (hA : SmoothFieldOfOrbit) (hK : IntegralEquationOfOrbit)
    (hB : FarFieldDecay)
    (h : ∃ (w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space), realization.F.IsOrbit (realization.rot R) w P) :
    PeriodicSimilarityProfileExists := by
  obtain ⟨w, P, R, hw⟩ := h
  obtain ⟨W, q, hS, hV⟩ := hA w P R hw
  have hR := isRegularOrbitField_of_smooth hS (hK w P R W q hw hS hV)
  obtain ⟨C, hC⟩ := hB W q P R hR
  exact periodicLerayProfileExists_of_regular hR hC

/-- If the three statements on orbits hold, the existence of a weak profile implies the existence of
a profile. The three statements are `SmoothFieldOfOrbit`, `IntegralEquationOfOrbit` and
`FarFieldDecay`, and the implication is `WeakPeriodicSimilarityProfileExists →
PeriodicSimilarityProfileExists`. The proof takes an orbit of the realization from
`Breakdown.WeakProfile.weakOrbitOfParts_holds`, applied to the statements of the folder `Weak` and
to the weak profile, and applies `periodicLerayProfileExists_of_orbit`. -/
theorem periodicLerayProfileExists_of_weak_of_parts (hA : SmoothFieldOfOrbit)
    (hK : IntegralEquationOfOrbit) (hB : FarFieldDecay) :
    WeakPeriodicSimilarityProfileExists → PeriodicSimilarityProfileExists := fun h =>
  periodicLerayProfileExists_of_orbit hA hK hB
    (WeakProfile.weakOrbitOfParts_holds WeakProfile.pairingVelocity_holds
      WeakProfile.velocityWeakGradient_holds WeakProfile.zeroGradientSix_holds
      WeakProfile.gradientFreqTr_holds WeakProfile.sliceEmbedding_holds
      WeakProfile.advectionByParts_holds WeakProfile.pairingDilate_holds
      WeakProfile.trilinearDilate_holds WeakProfile.sliceMeasurable_holds
      WeakProfile.scaledTestField_holds WeakProfile.sliceIntegrand_holds
      WeakProfile.similarityIdentity_holds
      (WeakProfile.physicalIdentity_of_parts WeakProfile.pairingVelocity_holds
        WeakProfile.velocityWeakGradient_holds)
      WeakProfile.constOfWeakDeriv_holds WeakProfile.goodTimes_holds WeakProfile.bilinIntegrable_holds
      WeakProfile.varConstInner_holds WeakProfile.varConstGood_holds WeakProfile.continuousVarConst_holds
      WeakProfile.mildFromGood_holds WeakProfile.globalRepresentative_holds
      WeakProfile.timeChangeNull_holds WeakProfile.physicalCurveMeasurable_holds h)

theorem breakdownOnTorus_of_weak_of_parts (hA : SmoothFieldOfOrbit) (hK : IntegralEquationOfOrbit)
    (hB : FarFieldDecay) : WeakPeriodicSimilarityProfileExists → BreakdownOnTorus := fun h =>
  Periodic.breakdownOnTorus_of_profile (periodicLerayProfileExists_of_weak_of_parts hA hK hB h)

end Breakdown.FarField
