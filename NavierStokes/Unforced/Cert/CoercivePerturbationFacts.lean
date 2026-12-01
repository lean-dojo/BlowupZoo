/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes

/-!
# Three basic facts about perturbations, stated as propositions

A perturbation is defined with little integrability: its velocity is only in `L⁶` at almost every
time, and its gradient is square integrable over a period. The lemmas on modes need more, and the
three facts they use are stated here as propositions, among them
`Breakdown.Coercive.PerturbationLocalIntegrabilityHolds`: `v`, `G` and `H` are locally integrable on
`ℝ × ℝ³`. `NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof` proves the three propositions.

## Motivation

A perturbation is defined with little integrability: the velocity is in `L⁶` at almost every
time, and the gradient, the trace of the second derivative and the transport field are square
integrable over one period. The lemmas on modes need more. This module states the three facts
that they use, so that a module can assume them without importing their proofs. It serves the
coercive estimate of a certificate (question `unforced`); the certificate, coercive, cell and
fractional chains reach it.

## The idea

The three statements are for every perturbation `v` with weak gradient `G` and weak second
derivative `H`. First, `v`, `G` and `H` are locally integrable on `ℝ × ℝ³`. Second, the full
second derivative is controlled by its trace: `∫₀¹∫ Σ_{j,l} |H eⱼ e_l|² ≤ ∫₀¹∫ |tr H|²`, the
inequality `‖∇²v‖ ≤ ‖Δv‖` in `L²`. Third, the velocity is square integrable on every ball over
one period: `∫₀¹∫_{|y| ≤ R} |v|² < ∞` for every `R`.

## Main results

The module has three definitions and no theorem.

* **definition** `Breakdown.Coercive.PerturbationLocalIntegrabilityHolds`: the first statement.
* **definition** `Breakdown.Coercive.PerturbationSecondDerivBoundHolds`: the second statement.
* **definition** `Breakdown.Coercive.PerturbationLocalSquareIntegrabilityHolds`: the third
  statement.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveNodes`.
`NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof` proves the three propositions
(`Breakdown.Coercive.perturbationLocalIntegrabilityHolds_proof`,
`Breakdown.Coercive.perturbationSecondDerivBoundHolds_proof`,
`Breakdown.Coercive.perturbationLocalSquareIntegrabilityHolds_proof`). They are hypotheses in
`NavierStokes.Unforced.Cert.CoerciveModeDerivative`,
`NavierStokes.Unforced.Cert.CoerciveModeRotation`, `NavierStokes.Unforced.Cert.CoercivePieceAbsorb`
and `NavierStokes.Unforced.Cert.CoerciveField`, among others.

## What stays open

Nothing is proved here. The three propositions are proved in
`NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof` without further hypotheses.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

/-- The proposition that for every perturbation `(v, G, H, g)` the fields `v`, `G` and `H` are
locally integrable on `ℝ × ℝ³`. -/
def PerturbationLocalIntegrabilityHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g →
    LocallyIntegrable (fun z : ℝ × Space => v z.1 z.2) volume ∧
      LocallyIntegrable (fun z : ℝ × Space => G z.1 z.2) volume ∧
      LocallyIntegrable (fun z : ℝ × Space => H z.1 z.2) volume

/-- The proposition that for every perturbation `(v, G, H, g)`,
`∫₀¹∫ Σ_{j,l} |H eⱼ e_l|² ≤ ∫₀¹∫ |tr H|²`. The full second derivative is controlled by its trace,
the inequality `‖∇²v‖ ≤ ‖Δv‖` in `L²` over a period. -/
def PerturbationSecondDerivBoundHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g →
    periodLIntegral (fun σ y => secondDerivSq (H σ y)) ≤ periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2)

/-- The proposition that the velocity `v` of every perturbation is square integrable on every ball
over one period: `∫₀¹∫_{|y| ≤ R} |v|² < ∞` for every `R`. -/
def PerturbationLocalSquareIntegrabilityHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g →
    ∀ R : ℝ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y in Metric.closedBall (0 : Space) R,
      ENNReal.ofReal (‖v σ y‖ ^ 2) < ⊤

end Coercive

end Breakdown
