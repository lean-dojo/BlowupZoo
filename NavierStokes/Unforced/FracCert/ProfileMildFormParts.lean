/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StMildProfile
public import NavierStokes.Unforced.FracCert.WeakNiceDrift
public import PDE.Analysis.Complex.Definitions

/-!
# Definitions and statements for the mild form of a weak rotating profile

## Motivation

The mild form of a weak rotating profile is proved in steps: a derivative, an integrability
statement and a limit, each first for pairings in physical space and then on the Fourier
side. This module defines the objects and states the steps. It serves the step "a weak
rotating profile is a profile" of the analogue with fractional dissipation
(question `unforced`).

## The idea

For a test field `φ` the orbit field at the self-similar time `τ` is
`heatField α (1 - e^{-τ}) (simAdj α a e^τ φ)`. The orbit pairing is the pairing of the velocity
of `x` with it, and the orbit generator is minus the pairing with its drift adjoint minus the
pairing with its fractional power. On the Fourier side the orbit symbol is the symbol of the
orbit field: the heat factor times a rotation of the rescaled symbol. The symbol pairing
`∫ ⟨f(ξ), (2π|ξ|)⁻¹ n(ξ)⟩ dξ` is the pairing of the velocity of `f` with the field of `n`.

## Main results

The module has definitions only.

* **definition** `Breakdown.FracCert.orbitPairing`, `Breakdown.FracCert.orbitGenerator`: the
  pairing and its formal derivative in `τ`.
* **definition** `Breakdown.FracCert.OrbitPairingDerivStatement`,
  `Breakdown.FracCert.OrbitGeneratorIntegrableStatement`,
  `Breakdown.FracCert.OrbitPairingLimitStatement`: for `1 < α < 5/4`, `x` in `X` and a nice
  field, the generator is the derivative of the pairing at each `τ ≥ 0`; it is integrable on
  `(0, ∞)`; the pairing tends to zero as `τ → ∞`.
* **definition** `Breakdown.FracCert.orbitSymbol`, `Breakdown.FracCert.symbolPairing`,
  `Breakdown.FracCert.orbitSymbolGenerator`: the same objects on the Fourier side.
* **definition** `Breakdown.FracCert.OrbitSymbolDerivStatement`,
  `Breakdown.FracCert.OrbitSymbolIntegrableStatement`,
  `Breakdown.FracCert.OrbitSymbolLimitStatement`: the three statements for `f` in `L²` and a
  nice symbol.
* **definition** `Breakdown.FracCert.OrbitSymbolBoundStatement`: for a nice symbol there is a
  function `B`, integrable on `(0, ∞)` and locally bounded, such that the orbit symbol, its
  drift symbol and `(2π|ξ|)^{2α}` times it, each divided by `2π|ξ|`, are at most
  `B(s) (1 + |ξ|)⁻²` for `s > -1`.
* **definition** `Breakdown.FracCert.OrbitScalarBoundStatement`: the scalar inequality behind
  that bound, for radii `ρ` between `r e^{s/(2α)}` and `R e^{s/(2α)}`.

## Relations

The module uses `heatField` of `NavierStokes.Unforced.FracCert.StMildProfile`, `simAdj` and
`driftAdjoint` of `NavierStokes.Unforced.FracCert.StWeak`, and the drift symbol of
`NavierStokes.Unforced.FracCert.WeakNiceDrift`. All statements are proved in
`NavierStokes.Unforced.FracCert.ProfileMildForm`, the only module that imports this one.

## What stays open

Nothing is claimed here: the module only defines and states.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq

def orbitPairing (α a : ℝ) (x : X) (φ : Space → Space) (τ : ℝ) : ℝ :=
  ∫ y, inner ℝ ((velocity x : Space → Space) y)
    (heatField α (1 - Real.exp (-τ)) (simAdj α a (Real.exp τ) φ) y)

def orbitGenerator (α a : ℝ) (x : X) (φ : Space → Space) (τ : ℝ) : ℝ :=
  -(∫ y, inner ℝ ((velocity x : Space → Space) y)
      (driftAdjoint α a (heatField α (1 - Real.exp (-τ)) (simAdj α a (Real.exp τ) φ)) y)) -
    ∫ y, inner ℝ ((velocity x : Space → Space) y)
      (fractionalPowerAt α (heatField α (1 - Real.exp (-τ)) (simAdj α a (Real.exp τ) φ)) y)

def OrbitPairingDerivStatement : Prop :=
  ∀ α a : ℝ, 1 < α → α < 5 / 4 → ∀ (x : X) (φ : Space → Space), IsNiceField φ →
    ∀ τ : ℝ, 0 ≤ τ → HasDerivAt (orbitPairing α a x φ) (orbitGenerator α a x φ τ) τ

def OrbitGeneratorIntegrableStatement : Prop :=
  ∀ α a : ℝ, 1 < α → α < 5 / 4 → ∀ (x : X) (φ : Space → Space), IsNiceField φ →
    IntegrableOn (orbitGenerator α a x φ) (Ioi 0)

def OrbitPairingLimitStatement : Prop :=
  ∀ α a : ℝ, 1 < α → α < 5 / 4 → ∀ (x : X) (φ : Space → Space), IsNiceField φ →
    Tendsto (orbitPairing α a x φ) atTop (𝓝 0)


def orbitSymbol (α a : ℝ) (m : Space → Coef) (τ : ℝ) (ξ : Space) : Coef :=
  Real.exp (-((1 - Real.exp (-τ)) * (2 * π * ‖ξ‖) ^ (2 * α))) •
    rotC (axialRotation (-(a * τ)))
      ((Real.exp τ ^ (4 * (1 / (2 * α)) - 1) * (Real.exp τ ^ (1 / (2 * α)))⁻¹ ^ 3) •
        m ((Real.exp τ ^ (1 / (2 * α)))⁻¹ • (axialRotation (-(a * τ))).symm ξ))

def symbolPairing (f n : Space → Coef) : ℝ :=
  ∫ ξ, inner ℝ (f ξ) (((2 * π * ‖ξ‖)⁻¹ : ℝ) • n ξ)

def orbitSymbolGenerator (α a : ℝ) (f m : Space → Coef) (τ : ℝ) : ℝ :=
  -symbolPairing f (Breakdown.FracInternal.NiceDrift.driftSym α a (orbitSymbol α a m τ)) -
    symbolPairing f (fun ξ => ((2 * π * ‖ξ‖) ^ (2 * α) : ℝ) • orbitSymbol α a m τ ξ)

def OrbitSymbolDerivStatement : Prop :=
  ∀ α a : ℝ, 1 < α → α < 5 / 4 → ∀ f : Space → Coef, MemLp f 2 volume →
    ∀ m : Space → Coef, IsNiceSymbol m → ∀ τ : ℝ, 0 ≤ τ →
      HasDerivAt (fun s => symbolPairing f (orbitSymbol α a m s)) (orbitSymbolGenerator α a f m τ) τ

def OrbitSymbolIntegrableStatement : Prop :=
  ∀ α a : ℝ, 1 < α → α < 5 / 4 → ∀ f : Space → Coef, MemLp f 2 volume →
    ∀ m : Space → Coef, IsNiceSymbol m → IntegrableOn (orbitSymbolGenerator α a f m) (Ioi 0)

def OrbitSymbolLimitStatement : Prop :=
  ∀ α a : ℝ, 1 < α → α < 5 / 4 → ∀ f : Space → Coef, MemLp f 2 volume →
    ∀ m : Space → Coef, IsNiceSymbol m →
      Tendsto (fun s => symbolPairing f (orbitSymbol α a m s)) atTop (𝓝 0)

def OrbitSymbolBoundStatement : Prop :=
  ∀ α a : ℝ, 1 < α → α < 5 / 4 → ∀ m : Space → Coef, IsNiceSymbol m →
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      (∀ τ₀ : ℝ, 0 ≤ τ₀ → ∃ ε > 0, ∃ C : ℝ, ∀ s ∈ Metric.ball τ₀ ε, B s ≤ C) ∧
      ∀ s : ℝ, -1 < s → ∀ ξ : Space,
        ‖((2 * π * ‖ξ‖)⁻¹ : ℝ) • Breakdown.FracInternal.NiceDrift.driftSym α a (orbitSymbol α a m s) ξ‖ ≤
            B s * ((1 + ‖ξ‖) ^ 2)⁻¹ ∧
          ‖((2 * π * ‖ξ‖)⁻¹ : ℝ) • (((2 * π * ‖ξ‖) ^ (2 * α) : ℝ) • orbitSymbol α a m s ξ)‖ ≤
            B s * ((1 + ‖ξ‖) ^ 2)⁻¹ ∧
          ‖((2 * π * ‖ξ‖)⁻¹ : ℝ) • orbitSymbol α a m s ξ‖ ≤ B s * ((1 + ‖ξ‖) ^ 2)⁻¹

def OrbitScalarBoundStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ r R : ℝ, 0 < r → r ≤ R →
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      (∀ τ₀ : ℝ, 0 ≤ τ₀ → ∃ ε > 0, ∃ C : ℝ, ∀ s ∈ Metric.ball τ₀ ε, B s ≤ C) ∧
      ∀ s : ℝ, -1 < s → ∀ ρ : ℝ, r * Real.exp s ^ (1 / (2 * α)) ≤ ρ → ρ ≤ R * Real.exp s ^ (1 / (2 * α)) →
        (2 * π * ρ)⁻¹ * Real.exp (-((1 - Real.exp (-s)) * (2 * π * ρ) ^ (2 * α))) *
            (Real.exp s ^ (4 * (1 / (2 * α)) - 1) * (Real.exp s ^ (1 / (2 * α)))⁻¹ ^ 3) *
            (1 + 2 * (2 * π * ρ) ^ (2 * α)) * (1 + ρ) ^ 2 ≤ B s

end Breakdown.FracCert
