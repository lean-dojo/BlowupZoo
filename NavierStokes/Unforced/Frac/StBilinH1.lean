/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StRealize
public import NavierStokes.Unforced.FreqTr.H1Consistency
public import PDE.Analysis.Complex.Definitions

/-!
# Statement: the bilinear term on a smooth field of class `H¹`

## Motivation

The regularity theory of the fractional chain needs the value of the bilinear term of
`Freq.X` on the embedding of an explicit smooth field. This module states that value as a
proposition, apart from the other statements of the realization because it needs the class
of `H¹` fields. It serves the regularity of mild solutions on `ℝ³`, in the analogue with
fractional dissipation (question `unforced`).

## The idea

An `H¹` field is smooth and divergence free, with the field and its partial derivatives in
`L²`. For such a field that is also bounded with bounded gradient, the advection term
`(f·∇)f` is in `L²`. The proposition says that the bilinear term at `(embedX f, embedX f)` is
minus the operator `fracHeatSolenoidal α τ` applied to it: the multiplier
`2π|ξ| e^{-τ(2π|ξ|)^{2α}}` on the Fourier side followed by the projection on `X`.

## Main results

The module has one definition, a proposition; it is not proved here.

* **definition** `Breakdown.Freq.FracBilinH1Formula`: for every `H¹` field `f` that is
  bounded with bounded gradient and every `τ > 0`,
  `fracBilinX α τ (embedX f) (embedX f) = -fracHeatSolenoidal α τ (toLpOrZero 2 ((f·∇)f))`.

## Relations

The module imports `NavierStokes.Unforced.Frac.StRealize` and
`NavierStokes.Unforced.FreqTr.H1Consistency`. The proposition is proved in
`NavierStokes.Unforced.Frac.RBilinH1` (`Breakdown.FracInternal.BilinH1.formula`), closed in
`NavierStokes.Unforced.Frac.RExports` and used by
`NavierStokes.Unforced.Frac.RegPowerBilinPhys`.

## What stays open

The module only states.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Freq

def FracBilinH1Formula (α : ℝ) : Prop :=
  ∀ f, IsH1Field f → (∃ C, ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C) → ∀ τ, 0 < τ →
    fracBilinX α τ (embedX f) (embedX f) = -fracHeatSolenoidal α τ (toLpOrZero 2 (fun x => advectionAt f x))

end Breakdown.Freq
