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
# Statements: a weak rotating profile with all moments is smooth and solves the equation

## Motivation

Once a weak rotating profile is known to have all moments, its field must be shown to be
smooth, divergence free, and a solution of the profile equation at every point, with a smooth
pressure. This module states that goal and three steps towards it. It serves the step "a weak
rotating profile is a profile" of the analogue with fractional dissipation
(question `unforced`).

## The idea

With all moments, the symbol of `U` and all its products with powers of `|ξ|` are integrable,
so the field `physField (symbolX U)` is smooth with bounded derivatives and equals the
velocity of `U` almost everywhere. The residual of the profile equation is then a continuous
field that pairs to zero with every test field whose symbol vanishes near the origin. A
continuous field with a weighted `L²` bound and this property vanishes: the low frequencies
that the test fields miss cannot carry it.

## Main results

The module has definitions only.

* **definition** `Breakdown.FracCert.HasAllSymbolL1Moments`: `(1 + |ξ|)ʲ |f(ξ)|` is integrable
  for every `j`.
* **definition** `Breakdown.FracCert.SymbolL1OfMomentsStatement`: for `x` in `X` with all
  moments, the symbol of `x` has all `L¹` moments and the velocity of `x` is
  `physField (symbolX x)` almost everywhere.
* **definition** `Breakdown.FracCert.FieldSmoothOfMomentsStatement`: the field of a symbol
  with all `L¹` moments and the symmetry of a real field is smooth, and each of its
  derivatives is bounded.
* **definition** `Breakdown.FracCert.WeakProfileRegularStatement`: for `1 < α < 5/4` and a weak
  rotating profile `U` with all moments, the field is smooth and divergence free, and there is
  a smooth `P` with `rotatingProfileResidual α a 1 (field) P = 0` at every point.
* **definition** `Breakdown.FracCert.LowFrequencyRemovalStatement`: a continuous `Θ` with
  `Θ/(1 + |y|)` in `L²` that pairs to zero with the field of every smooth symbol with compact
  support, zero near the origin and with the symmetry of a real field, is zero.

## Relations

The module uses `NavierStokes.Unforced.FracCert.StWeak` and
`NavierStokes.Unforced.FracCert.StatementsSmooth`. The propositions are proved in
`NavierStokes.Unforced.FracCert.WeakSymbolL1`, `NavierStokes.Unforced.FracCert.WeakFieldSmooth`,
`NavierStokes.Unforced.FracCert.WeakRegular` and
`NavierStokes.Unforced.FracCert.WeakLowFrequency`.

## What stays open

Nothing is claimed here: the module only defines and states.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

def HasAllSymbolL1Moments (f : Space → Coef) : Prop :=
  ∀ j : ℕ, Integrable (fun ξ => (1 + ‖ξ‖) ^ j * ‖f ξ‖)

def SymbolL1OfMomentsStatement : Prop :=
  ∀ x : X, HasAllMoments x → HasAllSymbolL1Moments (symbolX x) ∧
    (velocity x : Space → Space) =ᵐ[volume] physField (symbolX x)

def FieldSmoothOfMomentsStatement : Prop :=
  ∀ f : Space → Coef, HasAllSymbolL1Moments f → (∀ ξ, f (-ξ) = conjVec (f ξ)) →
    ContDiff ℝ ∞ (physField f) ∧ ∀ j : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j (physField f) y‖ ≤ C

def WeakProfileRegularStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ContDiff ℝ ∞ (physField (symbolX U)) ∧ (∀ y, divergenceAt (physField (symbolX U)) y = 0) ∧
    ∃ P : Space → ℝ, ContDiff ℝ ∞ P ∧ ∀ y, rotatingProfileResidual α a 1 (physField (symbolX U)) P y = 0

def LowFrequencyRemovalStatement : Prop :=
  ∀ Θ : Space → Space, Continuous Θ → MemLp (fun y => (1 + ‖y‖)⁻¹ • Θ y) 2 volume →
    (∀ m : Space → Coef, (∀ ξ, m (-ξ) = conjVec (m ξ)) → ContDiff ℝ ∞ m →
      HasCompactSupport m → (∃ r : ℝ, 0 < r ∧ ∀ ξ, ‖ξ‖ < r → m ξ = 0) →
      ∫ y, inner ℝ (Θ y) (physField m y) = 0) → ∀ y, Θ y = 0

end Breakdown.FracCert
