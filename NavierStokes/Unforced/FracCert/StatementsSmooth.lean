/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StRealize
public import NavierStokes.Unforced.Uniqueness.RegDefs
public import PDE.Analysis.Complex.Definitions

/-!
# Statements for the smoothing of mild solutions of the fractional equation

## Motivation

A mild solution of the fractional equation in the space `X` becomes smooth at once. In the
form needed here: at every positive time all moments of its symbol are finite. This module
defines the moments and states the steps of the proof. It serves the step "a weak rotating
profile is a profile" of the analogue with fractional dissipation (question `unforced`).

## The idea

An element `x` of `X` is the symbol `2π|ξ| û(ξ)` of a field `u`; `symbolX x` is `û`. The moment
of order `k` is `∫ |ξ|^{2k} |û|²`, and `x` has all moments if these are finite for all `k ≥ 1`.
A mild solution first gains the moment of the real order `α + 1/2`; this and the moment of
order one bound the `L¹` norm of the symbol; and with a bounded `L¹` norm each step of the
Duhamel formula gains one more order.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.FracCert.symbolX`, `Breakdown.FracCert.HasAllMoments`,
  `Breakdown.FracCert.fracHomSq`: the symbol of the field of `x`; finiteness of the moments of
  all orders `k ≥ 1`; the moment `∫ |ξ|^{2s} |û|²` of a real order `s`.
* **definition** `Breakdown.FracCert.IsConcreteFrame`: a framework for the exponent of `α`
  whose heat flow is `fracHeatX α` and whose bilinear term is `fracBilinX α`.
* **definition** `Breakdown.FracCert.MildFirstGainStatement`: for `1 < α < 5/4` a mild solution
  on `[0, t]` has the moment of order `α + 1/2` bounded on `[σ, t]` for each `σ > 0`.
* **definition** `Breakdown.FracCert.SupFromGainStatement`: for `s > 3/2` the `L¹` norm of the
  symbol is at most a constant times the sum of the square roots of the moments of the orders
  one and `s`.
* **definition** `Breakdown.FracCert.MildMomentStepStatement`: if the `L¹` norm of the symbol
  and the moment of order `k` are bounded on every `[σ, t]`, so is the moment of order `k + 1`.
* **definition** `Breakdown.FracCert.MildSmoothingStatement`: a mild solution on `[0, t]` has
  all moments at every time `σ` in `(0, t]`.
* **general lemma** `Breakdown.FracCert.aesm_symbolX`, in the last section of the file: basic facts
  that several modules use. Each has its own docstring.

## Relations

The module uses the framework of `NavierStokes.Unforced.Frac.StRealize` and the norms of
`NavierStokes.Unforced.Uniqueness.RegDefs`. The propositions are proved in
`NavierStokes.Unforced.FracCert.SmoothFirstGain`, `NavierStokes.Unforced.FracCert.SmoothSupGain`,
`NavierStokes.Unforced.FracCert.SmoothMomentStep` and
`NavierStokes.Unforced.FracCert.SmoothAssembly`.

## What stays open

Apart from the basic lemmas of the last section, nothing is claimed here: the rest only defines and
states. -/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

def symbolX (x : X) (ξ : Space) : Coef := ((2 * π * ‖ξ‖)⁻¹ : ℝ) • (x : L2C) ξ

def HasAllMoments (x : X) : Prop := ∀ k : ℕ, 1 ≤ k → homNormSq k (symbolX x) < ⊤

def fracHomSq (s : ℝ) (x : X) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * s)) * ‖symbolX x ξ‖ₑ ^ 2

def IsConcreteFrame (α : ℝ) (F : ScaledMildFramework X (dilExponent α)) : Prop :=
  F.G = fracHeatX α ∧ F.K = fracBilinX α

def MildFirstGainStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ F : ScaledMildFramework X (dilExponent α), IsConcreteFrame α F →
    ∀ (u : ℝ → X) (t : ℝ), 0 < t → F.IsMildOnIcc u 0 t → ∀ σ ∈ Ioc 0 t, ∃ C : ℝ,
      ∀ s ∈ Icc σ t, fracHomSq (α + 1 / 2) (u s) ≤ ENNReal.ofReal C

def SupFromGainStatement : Prop :=
  ∀ s : ℝ, 3 / 2 < s → ∃ C : ℝ, ∀ x : X, fracHomSq s x < ⊤ →
    freqL1Norm (symbolX x) ≤ ENNReal.ofReal C * (homNormSq 1 (symbolX x) ^ (1 / 2 : ℝ) + fracHomSq s x ^ (1 / 2 : ℝ))

def MildMomentStepStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ F : ScaledMildFramework X (dilExponent α), IsConcreteFrame α F →
    ∀ (u : ℝ → X) (t : ℝ), 0 < t → F.IsMildOnIcc u 0 t → ∀ k : ℕ, 1 ≤ k →
    (∀ σ ∈ Ioc 0 t, ∃ C : ℝ, ∀ s ∈ Icc σ t,
      freqL1Norm (symbolX (u s)) + homNormSq k (symbolX (u s)) ≤ ENNReal.ofReal C) →
    ∀ σ ∈ Ioc 0 t, ∃ C : ℝ, ∀ s ∈ Icc σ t, homNormSq (k + 1) (symbolX (u s)) ≤ ENNReal.ofReal C

def MildSmoothingStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ F : ScaledMildFramework X (dilExponent α), IsConcreteFrame α F →
    ∀ (u : ℝ → X) (t : ℝ), 0 < t → F.IsMildOnIcc u 0 t → ∀ σ ∈ Ioc 0 t, HasAllMoments (u σ)

end Breakdown.FracCert

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FracCert

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal in
/-- For every `x` in the symbol space `X`, the function `symbolX x`, which is
`ξ ↦ (2 * π * ‖ξ‖)⁻¹ • x ξ`, is almost everywhere strongly measurable on `ℝ³`. -/
theorem aesm_symbolX (x : Freq.X) : AEStronglyMeasurable (symbolX x) volume :=
  ((by fun_prop : Measurable fun ξ : Space => ((2 * π * ‖ξ‖)⁻¹ : ℝ)).aestronglyMeasurable).smul
    (Lp.aestronglyMeasurable _)

end Breakdown.FracCert
