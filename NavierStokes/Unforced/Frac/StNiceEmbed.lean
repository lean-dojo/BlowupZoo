/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StRealize

/-!
# Statement: the embeddings of `-Δφ` and of `(-Δ)^α φ` for a nice field

## Motivation

The passage from weak to mild solutions tests the equation with nice fields and reads the
result in `Freq.X`. This module states, as a proposition, how the embedding of a nice field
is related to the embeddings of its Laplacian and of its fractional power. It serves the
step "a weak solution is a mild solution" of the analogue with fractional dissipation
(question `unforced`). The cell layer of the unforced equations also reaches it.

## The idea

In `X` the relation `IsSspOf χ ψ` says that the symbol of `ψ` is `4π²|ξ|²` times the symbol
of `χ`, and `IsFracOf α χ ψ` says that it is `(2π|ξ|)^{2α}` times the symbol of `χ`. The
proposition asks both for `χ = embedX φ`, with `ψ = embedX (negSsp φ)` in the first case and
`ψ = embedX (fractionalPowerAt α φ)` in the second.

## Main results

The module has one definition, a proposition; it is not proved here.

* **definition** `Breakdown.Freq.FracNiceEmbedPower`: for every nice field `φ`,
  `IsSspOf (embedX φ) (embedX (negSsp φ))` and
  `IsFracOf α (embedX φ) (embedX (fractionalPowerAt α φ))`.

## Relations

The module imports `NavierStokes.Unforced.Frac.StRealize`. The proposition is proved in
`NavierStokes.Unforced.Frac.NNiceEmbed` (`Breakdown.Freq.fracNiceEmbedPower`) and is a
hypothesis of the lemmas of `NavierStokes.Unforced.Frac.RMildOfWeak`.

## What stays open

The module only states.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Freq

def FracNiceEmbedPower (α : ℝ) : Prop :=
  ∀ φ, IsNiceField φ → IsSspOf (embedX φ) (embedX (negSsp φ)) ∧
    IsFracOf α (embedX φ) (embedX (fractionalPowerAt α φ))

end Breakdown.Freq
