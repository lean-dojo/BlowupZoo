/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StDecay
public import NavierStokes.Unforced.Uniqueness.FundSolDefs
public import NavierStokes.Unforced.FracCert.WeakRegularParts
public import NavierStokes.Unforced.FracCert.StKernel
public import PDE.Analysis.Complex.Definitions

/-!
# Statements of the parts of the pressure decay of a rotating profile

## Motivation

The decay of the pressure of a rotating profile is proved in several lemmas. This module
states them as propositions, one for each lemma, and defines the Fourier multiplier of the
pressure. It serves the analogue with fractional dissipation of the step "a weak profile is
a profile" (question `unforced`).

## The idea

In all statements but the last, `1 < α < 5/4`, `U` is a weak rotating profile with all
moments whose field `V = profileField U` decays with all derivatives (`ProfileDecay α U`),
and `ΔQ` stands for `scalarSumSecondPartials Q`. The plan: a model pressure `Q` exists with
`ΔQ = -div((V·∇)V)` and with decaying derivatives; every smooth pressure `P` of the profile
equation solves the same Poisson equation; and a harmonic function whose gradient decays
has zero gradient. So `∇P = ∇Q`. The model pressure is `profilePressure U`; its decay
follows from a representation by the multipliers `-ξᵢ ξⱼ/|ξ|²` applied to the products
`Vᵢ Vⱼ`.

## Main results

The module has only definitions: eight propositions and one symbol.

* **definition** `Breakdown.FracCert.PressureModelStatement`: there is a smooth `Q` with
  `ΔQ = -div((V·∇)V)` at every point whose derivative of order `j+1` is at most
  `C (1+|y|)^(-(4α-1+j))`, for every `j`.
* **definition** `Breakdown.FracCert.PressureTraceStatement`: `Q = profilePressure U`
  satisfies `ΔQ = -div((V·∇)V)` at every point.
* **definition** `Breakdown.FracCert.ModelPressureDecayStatement`: the derivatives of
  `profilePressure U` have the decay of the first statement.
* **definition** `Breakdown.FracCert.pressureMultiplier`: the symbol `-ξᵢ ξⱼ/|ξ|²`.
* **definition** `Breakdown.FracCert.ProductWeightedSmoothStatement`: each product `Vᵢ Vⱼ`
  is smooth and its derivative of order `n` is at most `C (1+|y|)^(-(4α-2+n))`
  (`IsWeightedSmooth` with the exponent `4α-2`).
* **definition** `Breakdown.FracCert.PressureRepresentationStatement`: there are functions
  `Fᵢⱼ` that are the transforms of the products `Vᵢ Vⱼ` in the sense of `IsTransformOf`,
  such that `pressureMultiplier i j · Fᵢⱼ` has all moments in `L¹`, and `profilePressure U`
  is the sum of the real parts of the inverse transforms of these functions.
* **definition** `Breakdown.FracCert.ResidualDivergenceStatement`: every smooth `P` with
  `rotatingProfileResidual α a 1 V P = 0` satisfies `ΔP = -div((V·∇)V)`.
* **definition** `Breakdown.FracCert.PowerDivergenceFreeStatement`: the divergence of
  `fractionalPowerAt α V` is zero at every point.
* **definition** `Breakdown.FracCert.DecayingGradientVanishesStatement`: if `h` is smooth,
  `Δh = 0` and `|Dh(y)| ≤ K (1+|y|)^(-s)` for some `s > 0`, then `Dh = 0` everywhere.

## Relations

The propositions are proved in `NavierStokes.Unforced.FracCert.DecayPressure`,
`NavierStokes.Unforced.FracCert.DecayPressureTrace`,
`NavierStokes.Unforced.FracCert.DecayPressureModel`,
`NavierStokes.Unforced.FracCert.DecayPressureRep`,
`NavierStokes.Unforced.FracCert.DecayPressureDiv` and
`NavierStokes.Unforced.FracCert.DecayPressureVanish`.
`Breakdown.FracCert.pressureDecay_of_parts` combines them. `Breakdown.FracCert.ProfileDecay`
is defined in `NavierStokes.Unforced.FracCert.StDecay` and
`Breakdown.FracCert.profilePressure` in `NavierStokes.Unforced.FracCert.WeakRegularParts`.

## What stays open

Nothing is proved here: the module has definitions only. The folder proves all eight
propositions; `NavierStokes.Unforced.FracCert.Main` closes their hypotheses.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.FundSol

def PressureModelStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ProfileDecay α U → ∃ Q : Space → ℝ, ContDiff ℝ ∞ Q ∧
      (∀ y, scalarSumSecondPartials Q y = -divergenceAt (advectionAt (profileField U)) y) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ (j + 1) Q y‖ ≤ C * (1 + ‖y‖) ^ (-(4 * α - 1 + j))

def PressureTraceStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ProfileDecay α U →
      ∀ y, scalarSumSecondPartials (profilePressure U) y = -divergenceAt (advectionAt (profileField U)) y

def ModelPressureDecayStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ProfileDecay α U → ∀ j : ℕ, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ (j + 1) (profilePressure U) y‖ ≤ C * (1 + ‖y‖) ^ (-(4 * α - 1 + j))

def pressureMultiplier (i j : Fin 3) (ξ : Space) : ℂ := ((-(ξ i * ξ j / ‖ξ‖ ^ 2) : ℝ) : ℂ)

def ProductWeightedSmoothStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ProfileDecay α U → ∀ i j : Fin 3,
      IsWeightedSmooth (fun y => ((profileField U y i * profileField U y j : ℝ) : ℂ)) (4 * α - 2)

def PressureRepresentationStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ProfileDecay α U → ∃ F : Fin 3 → Fin 3 → Space → ℂ,
      (∀ i j, IsTransformOf (F i j) (fun y => ((profileField U y i * profileField U y j : ℝ) : ℂ))) ∧
      (∀ i j, HasMomentsInL1 (fun ξ => pressureMultiplier i j ξ * F i j ξ)) ∧
      ∀ y, profilePressure U y =
        ∑ i, ∑ j, (FourierTransform.fourierInv (fun ξ => pressureMultiplier i j ξ * F i j ξ) y).re

def ResidualDivergenceStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ProfileDecay α U → ∀ P : Space → ℝ, ContDiff ℝ ∞ P →
    (∀ y, rotatingProfileResidual α a 1 (profileField U) P y = 0) →
      ∀ y, scalarSumSecondPartials P y = -divergenceAt (advectionAt (profileField U)) y

def PowerDivergenceFreeStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ProfileDecay α U → ∀ y, divergenceAt (fractionalPowerAt α (profileField U)) y = 0

def DecayingGradientVanishesStatement : Prop :=
  ∀ h : Space → ℝ, ContDiff ℝ ∞ h → (∀ y, scalarSumSecondPartials h y = 0) →
    ∀ K s : ℝ, 0 < s → (∀ y, ‖fderiv ℝ h y‖ ≤ K * (1 + ‖y‖) ^ (-s)) → ∀ y, fderiv ℝ h y = 0

end Breakdown.FracCert
