/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegLocalAuxSymm
public import PDE.Analysis.Complex.Definitions

/-!
# A jointly measurable version of the nonlinear term along a curve

The bound of the Duhamel integral needs a family of symbols that is jointly measurable in time and
frequency. `Breakdown.SmoothFlow.exists_measurable_nonlin_curve` gives one for the nonlinear term:
if `a ≤ b`, each `G(s)` is measurable up to a null set and `s ↦ N(G(s))(ξ)` is continuous on
`[a, b]` for every `ξ`, there is a jointly measurable `u` with `u(s) = N(G(s))` for `s` in `[a, b]`.
The construction freezes the time outside `[a, b]` at the nearest endpoint.
`NavierStokes.Unforced.Uniqueness.RegLocalAuxEst` and
`NavierStokes.Unforced.Frac.RegPowerMildMapEst` use the result.

## Motivation

The bound of the Duhamel integral is stated for a family of symbols that is jointly measurable in
time and frequency. This module provides such a family for the nonlinear term along a curve. It
serves the local existence of the regularity step of the chain from a profile to the breakdown on
`ℝ³` (question `unforced`).

## The idea

The nonlinear term of a symbol that is measurable up to a null set is a measurable function of
`ξ`: each convolution is an integral depending measurably on `ξ`, and the projection `P(ξ)` is
measurable. If moreover `s ↦ N(G(s))(ξ)` is continuous on `[a, b]` for every `ξ`, then the
function that extends it as a constant outside `[a, b]` is continuous in `s` and measurable in
`ξ`, hence jointly measurable.

## Main results

* **general lemma** `Breakdown.SmoothFlow.measurable_nonlinSymbol` (in
  `NavierStokes.Unforced.Uniqueness.RegToolkitAuxTame`): for a symbol `f` that is measurable up to
  a null set, `N(f)` is measurable.
* **general lemma** `Breakdown.SmoothFlow.exists_measurable_nonlin_curve`: for `a ≤ b` and a family
  `G(s)` of symbols, measurable up to null sets for `s` in `[a, b]`, such that
  `s ↦ N(G(s))(ξ)` is continuous on `[a, b]` for every `ξ`, there is a jointly measurable
  `u(s, ξ)` with `u(s) = N(G(s))` for all `s` in `[a, b]`.

## Relations

Uses `Breakdown.SmoothFlow.nonlinSymbol_congr` of
`NavierStokes.Unforced.Uniqueness.RegToolkitAuxTame`. The second lemma is used by
`NavierStokes.Unforced.Uniqueness.RegLocalAuxEst` and by
`NavierStokes.Unforced.Frac.RegPowerMildMapEst`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- A curve `s ↦ N(G(s))` of nonlinear terms that is continuous in `s` at every frequency has a
jointly measurable version on `[a, b]`. For `a ≤ b` and symbols `G(s)` that are measurable up to
null sets for `s` in `[a, b]`, with `s ↦ N(G(s))(ξ)` continuous on `[a, b]` for every `ξ`, there is
`u` with `(s, ξ) ↦ u(s, ξ)` measurable and `u(s) = N(G(s))` for all `s` in `[a, b]`. Here
`N = nonlinSymbol`. -/
theorem exists_measurable_nonlin_curve {G : ℝ → Space → Coef} {a b : ℝ} (hab : a ≤ b)
    (hmeas : ∀ s ∈ Icc a b, AEStronglyMeasurable (G s) volume)
    (hc : ∀ ξ, ContinuousOn (fun s => nonlinSymbol (G s) ξ) (Icc a b)) :
    ∃ u : ℝ → Space → Coef, Measurable (Function.uncurry u) ∧
      ∀ s ∈ Icc a b, u s = nonlinSymbol (G s) := by
  refine ⟨fun s => nonlinSymbol (G (projIcc a b hab s : ℝ)), ?_, ?_⟩
  · refine measurable_uncurry_of_continuous_of_measurable (fun ξ => ?_) (fun s => ?_)
    · exact (hc ξ).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        (fun s => (projIcc a b hab s).2)
    · exact measurable_nonlinSymbol (hmeas _ (projIcc a b hab s).2)
  · intro s hs
    simp only [projIcc_of_mem hab hs]

end Breakdown.SmoothFlow
