/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Defs

/-!
# A weak profile in the time of period one: the conclusion of the fixed point

The fixed point of a certificate produces a weak solution in a time `σ` in which every field has
period one, with the period `P` as a coefficient of the equation. `Breakdown.IsSigmaProfile` lists
the conditions of such a solution, among them the weak equation:
`Breakdown.sigmaSimilarityIntegrand` is integrable on `ℝ × ℝ³` with integral zero for every
divergence-free test field. `Breakdown.weakPeriodicSimilarityProfileExists_of_sigma` of
`NavierStokes.Unforced.Cert.Rescale` shows that data with `IsSigmaProfile` give a weak profile.

## Motivation

The fixed point of a certificate produces a weak solution in a time `σ` in which every field
has period one; the period `P` of the profile is a coefficient of the equation. This module
states what such a solution is. It is the target of the fixed point in both forms of a
certificate (question `unforced`), in the chains certificate, coercive, cell and fractional.

## The idea

`IsSigmaProfile P W G H C` lists the conditions of a weak profile after the substitution
`s = Pσ`: `W` has period one in `σ`; `G` is the weak gradient of `W` at every time and `H`
the weak derivative of `G` at almost every time; the trace of `G` vanishes; `∫ |W|⁶ ≤ C` and
`∫ |G|² ≤ C` at every time; `H` is square integrable over a period; `W` is not zero almost
everywhere. The weak equation is tested against divergence-free test fields on space-time
with the integrand
`-(1/P) W·∂_σφ - W·φ - ½ W·(y·∇)φ + ∑ᵢ G(eᵢ)·∂ᵢφ - ∑ᵢ Wᵢ W·∂ᵢφ`. It differs from the
integrand of a weak profile only by the factor `1/P` at the time derivative. There is no
isometry: the field returns to itself after the time one.

## Main results

The module has two definitions and no theorem.

* **definition** `Breakdown.sigmaSimilarityIntegrand`: the integrand of the weak equation in
  the time `σ`, for a period `P`, a field `W`, its gradient `G` and a test field `φ`.
* **definition** `Breakdown.IsSigmaProfile`: the thirteen conditions above on `P`, `W`, `G`,
  `H`, `C`, among them `P > 0`, measurability, and the weak equation: the integrand is
  integrable on `ℝ × ℝ³` with integral zero for every divergence-free test field.

## Relations

The module imports only `NavierStokes.Unforced.Defs`. `NavierStokes.Unforced.Cert.Nodes` and
`NavierStokes.Unforced.Cert.ExtendedNodes` use the two definitions in the propositions
`Breakdown.Cert.HeldWeakEquationHolds` and `Breakdown.Cert.SigmaProfileOfHeldHolds` and their
extended versions. `Breakdown.weakPeriodicSimilarityProfileExists_of_sigma` of
`NavierStokes.Unforced.Cert.Rescale` shows that data with `IsSigmaProfile` give a weak profile.

## What stays open

The module proves nothing. That data with `IsSigmaProfile` exist is the conclusion of the
fixed point, which other modules prove from a certificate.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

/-- The integrand of the weak equation in the time `σ`, for a period `P`, a field `W`, its gradient
`G` and a test field `φ`. It is `-(1/P) W·∂_σφ` minus `W·φ` minus `½ W·(y·∇)φ` plus `∑ᵢ G(eᵢ)·∂ᵢφ`
minus `∑ᵢ Wᵢ W·∂ᵢφ`, at the point `z = (σ, y)`. -/
def sigmaSimilarityIntegrand (P : ℝ) (W : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (φ : ℝ → Space → Space) (z : ℝ × Space) : ℝ :=
  -(1 / P) * inner ℝ (W z.1 z.2) (deriv (fun σ => φ σ z.2) z.1)
    - inner ℝ (W z.1 z.2) (φ z.1 z.2)
    - (1 / 2 : ℝ) * inner ℝ (W z.1 z.2) (fderiv ℝ (φ z.1) z.2 z.2)
    + ∑ i : Fin 3, inner ℝ (G z.1 z.2 (unitVector i)) (fderiv ℝ (φ z.1) z.2 (unitVector i))
    - ∑ i : Fin 3, (W z.1 z.2) i * inner ℝ (W z.1 z.2) (fderiv ℝ (φ z.1) z.2 (unitVector i))

/-- The conditions of a weak profile in the time `σ` of period one, on a period `P > 0`, measurable
fields `W`, `G`, `H` and a bound `C`. `W` has period one in `σ` and is not almost everywhere zero,
`G` is the weak gradient of `W` at every time, with zero trace, `H` is the weak derivative of `G` at
almost every time and square integrable over a period, and `∫ |W|⁶ ≤ C` and `∫ |G|² ≤ C` at every
time. The weak equation: for every divergence-free test field `φ` on space-time,
`sigmaSimilarityIntegrand P W G φ` is integrable on `ℝ × ℝ³` with integral zero. -/
structure IsSigmaProfile (P : ℝ) (W : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (C : ℝ) : Prop where
  period_pos : 0 < P
  measurable_velocity : AEStronglyMeasurable (fun z : ℝ × Space => W z.1 z.2) volume
  measurable_gradient : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume
  measurable_secondDeriv : AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume
  periodic : ∀ σ y, W (σ + 1) y = W σ y
  weak_gradient : ∀ σ, IsWeakGradient (W σ) (G σ)
  weak_secondDeriv : ∀ᵐ σ, ∀ j : Fin 3,
    IsWeakGradient (fun y => G σ y (unitVector j)) (fun y => (H σ y).flip (unitVector j))
  divergence_free : ∀ σ, ∀ᵐ y, ∑ i : Fin 3, (G σ y (unitVector i)) i = 0
  sixth_power : ∀ σ, ∫⁻ y, ENNReal.ofReal (‖W σ y‖ ^ 6) ≤ ENNReal.ofReal C
  gradient_bound : ∀ σ, ∫⁻ y, ENNReal.ofReal (‖G σ y‖ ^ 2) ≤ ENNReal.ofReal C
  secondDeriv_finite : (∫⁻ σ in Set.Icc 0 1, ∫⁻ y, ENNReal.ofReal (‖H σ y‖ ^ 2)) < ⊤
  weak_equation : ∀ φ, IsSpaceTimeTestField φ →
    Integrable (sigmaSimilarityIntegrand P W G φ) ∧ ∫ z, sigmaSimilarityIntegrand P W G φ z = 0
  nonzero : ¬ (∀ᵐ z : ℝ × Space, W z.1 z.2 = 0)

end Breakdown
