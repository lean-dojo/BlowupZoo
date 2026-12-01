/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegLocalAuxSymm
public import NavierStokes.Unforced.Uniqueness.RegCurveAuxPointwise
public import PDE.Analysis.Complex.Definitions

/-!
# The nonlinear term at one frequency is continuous in time along a continuous curve

Along a curve `G` of symbols that is continuous in `Hᵐ` on `[a, b]`, with `m ≥ 1`, the nonlinear
term at a fixed frequency is continuous in time. This is
`Breakdown.SmoothFlow.continuousOn_nonlinSymbol_curve`: for every `ξ`, `s ↦ N(G(s))(ξ)` is
continuous on `[a, b]`. The proof shifts the curve to start at time zero and applies
`Breakdown.SmoothFlow.continuousOn_advectionSymbol_apply`.
`NavierStokes.Unforced.Uniqueness.RegLocalAuxEst` and
`NavierStokes.Unforced.Frac.RegPowerMildMapEst` use the result.

## Motivation

The estimates of the Picard map integrate the nonlinear term in time at each frequency. This
module proves that the integrand is continuous in time. It serves the local existence of the
regularity step of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The statement for curves on `[0, T]` that are continuous in `H¹` is
`Breakdown.SmoothFlow.continuousOn_advectionSymbol_apply`. A curve on `[a, b]` is shifted to
start at time zero, a curve that is continuous in `Hᵐ` with `m ≥ 1` is continuous in `H¹`, and
the projection `P(ξ)` is continuous.

## Main results

* **all** `Breakdown.SmoothFlow.continuousOn_nonlinSymbol_curve`: for `m ≥ 1`, a curve `G` that
  is continuous in `Hᵐ` on `[a, b]` and every `ξ`, the function `s ↦ N(G(s))(ξ)` is continuous
  on `[a, b]`.

## Relations

Uses `NavierStokes.Unforced.Uniqueness.RegCurveAuxPointwise` and
`NavierStokes.Unforced.Uniqueness.RegLocalAuxSymm`. Used by
`NavierStokes.Unforced.Uniqueness.RegLocalAuxEst` and by
`NavierStokes.Unforced.Frac.RegPowerMildMapEst`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem isHsCurve_shift {m : ℕ} (hm : 1 ≤ m) {G : ℝ → Space → Coef} {a b : ℝ}
    (hG : IsHsCurve m G a b) : IsHsCurve 1 (fun s => G (s + a)) 0 (b - a) := by
  obtain ⟨h1, h2⟩ := hG
  have hmap : MapsTo (fun s : ℝ => s + a) (Icc 0 (b - a)) (Icc a b) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨fun t ht => ?_, fun t₀ ht₀ => ?_⟩
  · obtain ⟨hm1, hs1⟩ := h1 (t + a) (hmap ht)
    exact ⟨hm1, lt_of_le_of_lt (hsNormSq_le_of_le hm _) hs1⟩
  · have hc : Tendsto (fun s : ℝ => s + a) (𝓝[Icc 0 (b - a)] t₀) (𝓝[Icc a b] (t₀ + a)) :=
      ((continuous_add_const a).continuousWithinAt).tendsto_nhdsWithin hmap
    have hlim := (h2 (t₀ + a) (hmap ht₀)).comp hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun s => ?_
    exact hsNormSq_le_of_le hm _

/-- For `m ≥ 1`, a curve `G` that is continuous in `Hᵐ` on `[a, b]` and every `ξ`, the function
`s ↦ nonlinSymbol (G s) ξ` is continuous on `[a, b]`. -/
theorem continuousOn_nonlinSymbol_curve {m : ℕ} (hm : 1 ≤ m) {G : ℝ → Space → Coef} {a b : ℝ}
    (hG : IsHsCurve m G a b) (ξ : Space) :
    ContinuousOn (fun s => nonlinSymbol (G s) ξ) (Icc a b) := by
  have hA := continuousOn_advectionSymbol_apply (isHsCurve_shift hm hG) ξ
  have hmap : MapsTo (fun s : ℝ => s - a) (Icc a b) (Icc 0 (b - a)) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hB : ContinuousOn (fun s => advectionSymbol (G s) ξ) (Icc a b) := by
    have := hA.comp (continuous_id.sub continuous_const).continuousOn hmap
    refine this.congr fun s _ => ?_
    simp
  exact ((continuous_projC_fixed ξ).comp_continuousOn hB).neg

end Breakdown.SmoothFlow
