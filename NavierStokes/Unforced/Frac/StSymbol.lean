/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StOperator
public import PDE.Analysis.Complex.Definitions

/-!
# Two statements behind the Fourier symbol of the fractional power operator

## Motivation

The operator `(-Δ)^α` is defined by an integral over the increment `z`. To find its Fourier
symbol one takes the Fourier transform in `x` under that integral. Which two facts allow the
exchange? This module states them. It serves the analogue with fractional dissipation, the
lemma on the symbol of the operator (question `unforced`); the cell layer of the unforced
equations also reaches it.

## The idea

For a Schwartz field `φ` and a fixed `z`, the remainder
`R_φ(x, z) = φ(x+z) - φ(x) - Dφ(x)z - ½ D²φ(x)(z, z)` has the Fourier transform
`(e^(2πi z·ξ) - 1 - 2πi z·ξ + 2π² (z·ξ)²) φ̂(ξ)`: a translation becomes a phase and a
derivative becomes a factor `2πi ξ`. The function `|z|^(-(3+2α)) |R_φ(x, z)|` is integrable
in `(x, z)` jointly for `1 < α < 3/2`. With both facts the theorem of Fubini exchanges the
integral over `z` with the Fourier transform.

## Main results

The module has only definitions.

* **definition** `Breakdown.phaseRemainder`: the factor
  `e^(2πi z·ξ) - 1 - 2πi z·ξ + 2π² (z·ξ)²`.
* **definition** `Breakdown.RemainderTransformStatement`: for every Schwartz field `φ` and
  all `z`, `ξ`, the Fourier transform of `x ↦ R_φ(x, z)` at `ξ` is `phaseRemainder ξ z`
  times the Fourier transform of `φ` at `ξ`.
* **definition** `Breakdown.RemainderProductIntegrableStatement`: for `1 < α < 3/2` and every
  Schwartz field `φ`, the function `(x, z) ↦ |z|^(-(3+2α)) ‖R_φ(x, z)‖` is integrable on
  `ℝ³ × ℝ³`.

## Relations

The module imports `NavierStokes.Unforced.Frac.StOperator`. The two propositions are proved
in `NavierStokes.Unforced.Frac.OpRemainderTransform` and
`NavierStokes.Unforced.Frac.OpRemainderProduct`, and
`NavierStokes.Unforced.Frac.OpSymbolExchange` uses both for
`Breakdown.SymbolExchangeStatement`.

## What stays open

Nothing is proved here: the module has definitions only.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Real

noncomputable section

namespace Breakdown

def phaseRemainder (ξ z : Space) : ℂ :=
  Complex.exp (((2 * π * inner ℝ z ξ : ℝ) : ℂ) * Complex.I) - 1
    - ((2 * π * inner ℝ z ξ : ℝ) : ℂ) * Complex.I + ((2 * π ^ 2 * (inner ℝ z ξ) ^ 2 : ℝ) : ℂ)

def RemainderTransformStatement : Prop :=
  ∀ φ : SchwartzMap Space Space, ∀ z ξ : Space,
    FourierTransform.fourier (fun x => Freq.complexifyVec (secondOrderRemainder φ x z)) ξ =
      phaseRemainder ξ z • FourierTransform.fourier (fun x => Freq.complexifyVec (φ x)) ξ

def RemainderProductIntegrableStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ φ : SchwartzMap Space Space,
    Integrable (fun p : Space × Space => ‖p.2‖ ^ (-(3 + 2 * α)) * ‖secondOrderRemainder φ p.1 p.2‖)
      (volume.prod volume)

end Breakdown
