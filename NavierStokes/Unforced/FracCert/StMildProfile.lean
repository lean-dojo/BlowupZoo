/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StWeak
public import NavierStokes.Unforced.FracCert.StatementsSmooth
public import PDE.Analysis.Complex.Definitions

/-!
# Statements: a weak rotating profile is a mild solution with all moments

## Motivation

The regularity of a weak rotating profile starts from its mild form: the self-similar curve
`s ↦ simOp α a (1 - s) U` satisfies the Duhamel formula of the fractional equation in the
space `X`. This module states the pairings that prove the mild form and the conclusion that
the profile has all moments. It serves the step "a weak rotating profile is a profile" of the
analogue with fractional dissipation (question `unforced`).

## The idea

All identities are tested with nice fields. The fractional heat flow acts on a test field as
`heatField α τ φ`, the inverse transform of `exp(-τ (2π|ξ|)^{2α})` times the transform of `φ`.
The statements say that the heat flow and the bilinear term of the equation, defined on `X`,
are represented by pairings with such fields, that nice fields separate the points of `X`,
that the fractional power commutes with the self-similar change of variables, and that the
self-similar maps form a group and keep moments.

## Main results

The module has definitions only.

* **definition** `Breakdown.FracCert.heatField`: the fractional heat flow on a field.
* **definition** `Breakdown.FracCert.NiceHeatStatement`: for a nice `φ`, `heatField α τ φ` is
  nice and `∫ ⟨velocity (fracHeatX α τ x), φ⟩ = ∫ ⟨velocity x, heatField α τ φ⟩`.
* **definition** `Breakdown.FracCert.NiceAnnihilatorStatement`: an element of `X` whose
  velocity pairs to zero with all nice fields is zero.
* **definition** `Breakdown.FracCert.BilinPairingStatement`:
  `∫ ⟨velocity (fracBilinX α τ u u), φ⟩ = -trilinear u u (heatField α τ φ)`.
* **definition** `Breakdown.FracCert.PowerSimAdjStatement`:
  `(-Δ)^α (simAdj α a μ φ) = μ · simAdj α a μ ((-Δ)^α φ)`.
* **definition** `Breakdown.FracCert.MildOfWeakProfileStatement`: for a weak rotating profile
  `U` the curve `s ↦ simOp α a (1 - s) U` is a mild solution on `[0, t]` for `0 < t < 1`.
* **definition** `Breakdown.FracCert.SimOpComposeStatement`,
  `Breakdown.FracCert.SimOpMomentsStatement`: `simOp α a 1` is the identity and
  `simOp α a μ ∘ simOp α a ν = simOp α a (μ ν)`; `simOp` keeps `HasAllMoments`.
* **definition** `Breakdown.FracCert.ProfileMomentsStatement`: a weak rotating profile has all
  moments.

## Relations

The module uses `NavierStokes.Unforced.FracCert.StWeak` and
`NavierStokes.Unforced.FracCert.StatementsSmooth`. The propositions are proved in
`NavierStokes.Unforced.FracCert.MildNiceHeat`, `NavierStokes.Unforced.FracCert.MildAnnihilator`,
`NavierStokes.Unforced.FracCert.MildBilinPairing`, `NavierStokes.Unforced.FracCert.MildPowerSim`,
`NavierStokes.Unforced.FracCert.MildProfileOrbit`, `NavierStokes.Unforced.FracCert.MildSimCompose`,
`NavierStokes.Unforced.FracCert.MildSimMoments` and
`NavierStokes.Unforced.FracCert.MildProfileMoments`.

## What stays open

Nothing is claimed here: the module only defines and states.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq

def heatField (α τ : ℝ) (φ : Space → Space) (y : Space) : Space :=
  realVec (FourierTransform.fourierInv (fun ξ => Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α))) •
    FourierTransform.fourier (fun x => complexifyVec (φ x)) ξ) y)

def NiceHeatStatement : Prop :=
  ∀ α τ : ℝ, 1 < α → 0 ≤ τ → ∀ φ, IsNiceField φ → IsNiceField (heatField α τ φ) ∧
    ∀ x : X, ∫ y, inner ℝ ((velocity (fracHeatX α τ x) : Space → Space) y) (φ y) =
      ∫ y, inner ℝ ((velocity x : Space → Space) y) (heatField α τ φ y)

def NiceAnnihilatorStatement : Prop :=
  ∀ z : X, (∀ φ, IsNiceField φ → ∫ y, inner ℝ ((velocity z : Space → Space) y) (φ y) = 0) → z = 0

def BilinPairingStatement : Prop :=
  ∀ α τ : ℝ, 1 < α → 0 < τ → ∀ u : X, ∀ φ, IsNiceField φ →
    ∫ y, inner ℝ ((velocity (fracBilinX α τ u u) : Space → Space) y) (φ y) =
      -trilinear u u (heatField α τ φ)

def PowerSimAdjStatement : Prop :=
  ∀ α a μ : ℝ, 1 < α → 0 < μ → ∀ φ, IsNiceField φ →
    fractionalPowerAt α (simAdj α a μ φ) = μ • simAdj α a μ (fractionalPowerAt α φ)

def MildOfWeakProfileStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U →
    ∀ F : ScaledMildFramework X (dilExponent α), IsConcreteFrame α F →
    ∀ t : ℝ, 0 < t → t < 1 → F.IsMildOnIcc (fun s => simOp α a (1 - s) U) 0 t

def SimOpComposeStatement : Prop :=
  ∀ α a : ℝ, 1 < α → (∀ x : X, simOp α a 1 x = x) ∧
    ∀ μ ν : ℝ, 0 < μ → 0 < ν → ∀ x : X, simOp α a μ (simOp α a ν x) = simOp α a (μ * ν) x

def SimOpMomentsStatement : Prop :=
  ∀ α a μ : ℝ, 1 < α → 0 < μ → ∀ x : X, HasAllMoments x → HasAllMoments (simOp α a μ x)

def ProfileMomentsStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U

end Breakdown.FracCert
