/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart1
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart2
public import PDE.Analysis.Complex.Definitions

/-!
# The Picard map sends continuous curves in `Hᵐ` to continuous curves in `Hᵐ`

The Picard map of a curve `G` of symbols is the heat part `e^{-4π²(t-a)|ξ|²} F₀` plus the Duhamel
integral `∫ₐᵗ e^{-4π²(t-s)|ξ|²} N(G(s)) ds`. `Breakdown.SmoothFlow.varConstMap_isHsCurve` shows
that, for `m ≥ 3`, `δ > 0` and a measurable `F₀` with finite `Hᵐ` norm, it sends a curve that is
continuous in `Hᵐ` on `[a, a + δ]` to a curve of the same kind.
`NavierStokes.Unforced.Uniqueness.RegLocalAuxFix` applies it to every Picard iterate and to their
limit.

## Motivation

The fixed point argument for local existence iterates the Picard map on curves that are continuous
in `Hᵐ`. This module proves that the map preserves this class. It serves the local existence of
the regularity step of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The Picard map of a curve `G` is the sum of the heat part `e^{-4π²(t-a)|ξ|²} F₀` and the
integral `∫ₐᵗ e^{-4π²(t-s)|ξ|²} N(G(s)) ds`. The heat part is continuous in `Hᵐ` when `F₀` has
finite `Hᵐ` norm. The nonlinear term of a curve that is continuous in `Hᵐ` is jointly
measurable and bounded in `H^{m-1}`, and the integral against the heat factor gains one
derivative, so the integral part is continuous in `Hᵐ`. A sum of two continuous curves is
continuous.

## Main results

* **all** `Breakdown.SmoothFlow.varConstMap_isHsCurve`: for `m ≥ 3`, `δ > 0`, a measurable
  symbol `F₀` with finite `Hᵐ` norm and a curve `G` that is continuous in `Hᵐ` on `[a, a + δ]`,
  the Picard map of `G` with initial symbol `F₀` is continuous in `Hᵐ` on `[a, a + δ]`.

## Relations

Uses `Breakdown.SmoothFlow.varConstIntegral_isHsCurve` of
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart1`,
`Breakdown.SmoothFlow.hsNormSq_nonlinSymbol_curve_le` and
`Breakdown.SmoothFlow.nonlinSymbol_aestronglyMeasurable_curve` of
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart2`, and the continuity of the heat part
from the modules they import. Used by `NavierStokes.Unforced.Uniqueness.RegLocalAuxFix`.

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

private theorem heatPart_isHsCurve (m : ℕ) (a b : ℝ) {F₀ : Space → Coef}
    (hF₀ : AEStronglyMeasurable F₀ volume) (hF₀m : hsNormSq m F₀ < ⊤) :
    IsHsCurve m (heatPart a F₀) a b := by
  refine ⟨fun t ht => ⟨?_, ?_⟩, fun t₀ ht₀ => tendsto_hsNormSq_heatPart hF₀ hF₀m t₀ ht₀⟩
  · have hc : Continuous (fun ξ : Space => ((heatSymbol (t - a) ξ : ℝ) : ℂ)) := by
      unfold heatSymbol
      fun_prop
    exact hc.aestronglyMeasurable.smul hF₀
  · have h := fracNormSq_heatPart_le (m : ℝ) ht.1 F₀
    rw [fracNormSq_natCast, fracNormSq_natCast] at h
    exact lt_of_le_of_lt h hF₀m

/-- The Picard map sends a continuous curve in `Hᵐ` on `[a, a + δ]` to a continuous curve in `Hᵐ`.
Here `m ≥ 3`, `δ > 0`, and the initial symbol `F₀` is measurable with finite `Hᵐ` norm. The proof
writes `varConstMap a F₀ G` as `heatPart a F₀` plus `varConstIntegral a` of the nonlinear term: the
first is a continuous curve by `heatPart_isHsCurve`, the second by `varConstIntegral_isHsCurve` with
the bound `hsNormSq_nonlinSymbol_curve_le` of the nonlinear term in `H^{m-1}`, and `isHsCurve_add`
adds them. -/
theorem varConstMap_isHsCurve (m : ℕ) (hm : 3 ≤ m) (a δ : ℝ) (F₀ : Space → Coef)
    (G : ℝ → Space → Coef) (_hδ : 0 < δ) (hF₀ : AEStronglyMeasurable F₀ volume)
    (hF₀m : hsNormSq m F₀ < ⊤) (hG : IsHsCurve m G a (a + δ)) :
    IsHsCurve m (varConstMap a F₀ G) a (a + δ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨K, hK⟩ := hsNormSq_nonlinSymbol_curve_le (by omega) hG
  have hN := nonlinSymbol_aestronglyMeasurable_curve (by omega) hG
  have hD := varConstIntegral_isHsCurve k (fun s => nonlinSymbol (G s)) K hN hK
  have hH := heatPart_isHsCurve (k + 1) a (a + δ) hF₀ hF₀m
  have he : varConstMap a F₀ G = fun t => heatPart a F₀ t + varConstIntegral a (fun s => nonlinSymbol (G s)) t := by
    funext t ξ
    rfl
  rw [he]
  exact isHsCurve_add hH hD

end Breakdown.SmoothFlow
