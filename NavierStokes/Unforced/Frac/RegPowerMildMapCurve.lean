/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart2
public import PDE.Analysis.Complex.Definitions

/-!
# The Duhamel map sends continuous curves in a Sobolev class to such curves

## Motivation

The fixed point argument iterates the Duhamel map in the space of continuous curves with
values in the Sobolev class of order `m ≥ 3`. This module proves that the map stays in that
space. It serves the local existence step in the regularity of mild solutions on `ℝ³`, in
the analogue with fractional dissipation (question `unforced`).

## The idea

The image of `G` is the free part `e^{-(t-a)L} F₀` plus the Duhamel integral of `N(G(s))`.
The free part is a continuous curve in the class of order `m` by the heat part statement.
For a continuous curve `G` in the class of order `m ≥ 3`, the nonlinear term `N(G(s))` is
bounded in the class of order `m - 1` and jointly measurable (lemmas of the folder
`Uniqueness`), so its Duhamel integral is a continuous curve in the class of order `m`. The
sum of two such curves is such a curve.

## Main results

* **all** `Breakdown.SmoothFlow.powerMildMapCurve_of`: `PowerMildIntegralCurveStatement α` and
  `PowerHeatPartStatement α` imply `PowerMildMapCurveStatement α` (the hypothesis `α > 1` is
  not used): for `m ≥ 3`, `δ > 0`, a measurable `F₀` with `hsNormSq m F₀ < ∞` and a curve `G`
  in the Sobolev class of order `m` on `[a, a + δ]`, `powerMildMap α a F₀ G` is a curve in the
  same class on `[a, a + δ]`.

The 2 private declarations say that the sum of two curves is a curve and that the free part
is a curve.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpaceReg`; the module uses
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart2`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of
`Breakdown.SmoothFlow.powerFixedPoint_of`.

## What stays open

The two propositions are hypotheses here; `Breakdown.SmoothFlow.powerMildIntegralCurve` and
`Breakdown.SmoothFlow.powerHeatPart_holds` prove them.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem powerMapCurve_heat {α : ℝ} (h2 : PowerHeatPartStatement α) (m : ℕ) (a b : ℝ)
    {F₀ : Space → Coef} (hF₀ : AEStronglyMeasurable F₀ volume) (hF₀m : hsNormSq m F₀ < ⊤) :
    IsHsCurve m (powerHeatPart α a F₀) a b := by
  obtain ⟨hmeas, hle, hcont⟩ := h2
  refine ⟨fun t ht => ⟨hmeas F₀ hF₀ a t, ?_⟩, fun t₀ ht₀ => hcont m F₀ hF₀ hF₀m a b t₀ ht₀⟩
  have h := hle (m : ℝ) a t ht.1 F₀
  rw [fracNormSq_natCast, fracNormSq_natCast] at h
  exact lt_of_le_of_lt h hF₀m

theorem powerMildMapCurve_of (α : ℝ) (_hα : 1 < α) (h1 : PowerMildIntegralCurveStatement α)
    (h2 : PowerHeatPartStatement α) : PowerMildMapCurveStatement α := by
  intro m hm a δ F₀ G _hδ hF₀ hF₀m hG
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨K, hK⟩ := hsNormSq_nonlinSymbol_curve_le (by omega) hG
  have hN := nonlinSymbol_aestronglyMeasurable_curve (by omega) hG
  have hD := h1 k a (a + δ) (fun s => nonlinSymbol (G s)) K hN hK
  have hH := powerMapCurve_heat h2 (k + 1) a (a + δ) hF₀ hF₀m
  have he : powerMildMap α a F₀ G =
      fun t => powerHeatPart α a F₀ t + powerMildIntegral α a (fun s => nonlinSymbol (G s)) t := by
    funext t ξ
    rfl
  rw [he]
  exact isHsCurve_add hH hD

end Breakdown.SmoothFlow
