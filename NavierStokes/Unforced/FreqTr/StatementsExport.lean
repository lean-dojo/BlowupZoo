/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions

/-!
# Statement: the symbol of a smooth field of class `H¹` gives back the field

The embedding is also needed for smooth divergence-free fields `f` with `f` and its first partial
derivatives in `L²`, a class without pointwise decay. We define this class as
`Breakdown.Freq.IsH1Field` and state `Breakdown.Freq.H1Consistency`: for such `f`, `ofGrad f` lies
in `Sig`, and almost everywhere `velocity (embedX f) = f` and `partialX j (embedX f) = ∂ⱼf`.
`NavierStokes.Unforced.FreqTr.H1Consistency` proves the statement, and
`NavierStokes.Unforced.FreqTr.BilinH1` takes it as a hypothesis.

## Motivation

A smooth solution at a positive time is a smooth divergence-free field with `f` and `∇f` in
`L²`, which need not have the pointwise decay of a decay field. The proof that a mild solution
from a test field is a smooth solution (`Breakdown.MildRegular`) needs the embedding for this
class. This module defines the class and states the consistency of the embedding as a
proposition (step 3 of the chain; question `unforced`). Every headline chain reaches it.

## The idea

`IsH1Field f` asks that `f` is smooth, divergence free, in `L²`, and that its first partial
derivatives are in `L²`. `H1Consistency` says that for such a field the symbol `ofGrad f` lies
in the subspace `Sig`, so that `embedX f` is this symbol, and that the velocity and the
derivatives read off from the symbol are `f` and `∂ⱼf` almost everywhere.

## Main results

The module has two definitions.

* **definition** `Breakdown.Freq.IsH1Field`: `f` is smooth and divergence free, `f` is in
  `L²`, and each partial derivative of `f` is in `L²`.
* **definition** `Breakdown.Freq.H1Consistency`: for every `f` with `IsH1Field f`,
  `ofGrad f` lies in `Sig`, and almost everywhere `velocity (embedX f) = f` and
  `partialX j (embedX f) = ∂ⱼf` for each `j`.

## Relations

The module imports `NavierStokes.Unforced.FreqTr.Statements`.
`NavierStokes.Unforced.FreqTr.H1Consistency` proves the statement
(`Breakdown.Freq.h1Consistency`). `NavierStokes.Unforced.FreqTr.BilinH1`,
`NavierStokes.Unforced.Uniqueness.RegGlue` and `NavierStokes.Unforced.Uniqueness.RegIdentify`
take it as a hypothesis. The class `Breakdown.Freq.IsH1Field` is used in 12 modules.

## What stays open

Nothing is claimed here: the module only states. The proposition is proved in
`NavierStokes.Unforced.FreqTr.H1Consistency` and closed in
`NavierStokes.Unforced.FreqTr.Realization`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

/-- The condition that `f` is smooth and divergence free, `f` is in `L²`, and each partial
derivative of `f` is in `L²`. -/
def IsH1Field (f : Space → Space) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ x, divergenceAt f x = 0) ∧ MemLp f 2 volume ∧
    ∀ k, MemLp (partialField f k) 2 volume

/-- The proposition that for every `f` with `IsH1Field f`, `ofGrad f` lies in `Sig`. It also says
that almost everywhere `velocity (embedX f) = f` and `partialX j (embedX f) = partialField f j` for
each `j`. -/
def H1Consistency : Prop :=
  ∀ f, IsH1Field f → ofGrad f ∈ Sig ∧
    (velocity (embedX f) : Space → Space) =ᵐ[volume] f ∧
    ∀ j, (partialX j (embedX f) : Space → Space) =ᵐ[volume] partialField f j

end Breakdown.Freq
