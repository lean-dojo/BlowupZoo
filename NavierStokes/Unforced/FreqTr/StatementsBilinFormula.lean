/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.StatementsExport
public import PDE.Analysis.Complex.Definitions

/-!
# Statement: the bilinear term of a smooth field of class `H¹`

## Motivation

The proof that a mild solution from a test field is a smooth solution (`Breakdown.MildRegular`)
needs the bilinear term of the mild formulation in physical terms. This module states the
needed identity as a proposition, so that the modules of `Uniqueness` can take it as a
hypothesis without importing its proof (step 3 of the chain; question `unforced`). Every
headline chain reaches it.

## The idea

For a smooth divergence-free field `f` with `f` and `∇f` in `L²` and bounded, the statement
says `K τ (f, f) = -heatDivFree τ ((f·∇)f)` for every `τ > 0`. The operator `heatDivFree τ`
takes the Fourier transform, multiplies by `2π|ξ| exp(-4π² τ |ξ|²)` and projects on `X`. In
physical space the right side is `-e^{τΔ} P (f·∇)f`, with `P` the projection on
divergence-free fields.

## Main results

The module has one definition.

* **definition** `Breakdown.Freq.BilinH1Formula`: for every field `f` with `IsH1Field f` and
  with `‖f‖` and `‖∇f‖` bounded, and every `τ > 0`,
  `bilinX τ (embedX f) (embedX f) = -heatDivFree τ ((f·∇)f)`.

## Relations

The module imports `NavierStokes.Unforced.FreqTr.StatementsExport`, which defines
`Breakdown.Freq.IsH1Field`. `NavierStokes.Unforced.FreqTr.BilinH1` proves the statement
(`Breakdown.Freq.bilinH1Formula`). `NavierStokes.Unforced.Uniqueness.RegGlue`,
`NavierStokes.Unforced.Uniqueness.RegIdentify` and
`NavierStokes.Unforced.Uniqueness.RegIdentifyAux` take it as a hypothesis.

## What stays open

Nothing is claimed here: the module only states. The proposition is proved in
`NavierStokes.Unforced.FreqTr.BilinH1` and closed in `NavierStokes.Unforced.FreqTr.Realization`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

/-- The proposition that `bilinX τ (embedX f) (embedX f) = -heatDivFree τ ((f·∇)f)` for `τ > 0` and
every `f` with `IsH1Field f` and `‖f‖`, `‖∇f‖` bounded. Here `(f·∇)f` stands for
`toLpOrZero 2 (fun x => advectionAt f x)`. -/
def BilinH1Formula : Prop :=
  ∀ f, IsH1Field f → (∃ C, ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C) → ∀ τ, 0 < τ →
    bilinX τ (embedX f) (embedX f) = -heatDivFree τ (toLpOrZero 2 (fun x => advectionAt f x))

end Breakdown.Freq
