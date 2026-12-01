/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegLocalAuxFix
public import PDE.Analysis.Complex.Definitions

/-!
# Local existence of a solution on the Fourier side in the Sobolev class of order `m ≥ 3`

A solution on the Fourier side exists for a time that depends only on a bound of the `Hᵐ` norm of
the data. `Breakdown.SmoothFlow.exists_local_varConst` says: for `m ≥ 3` and real `R` there is
`δ > 0` such that every measurable solenoidal `F₀` with `‖F₀‖²_{Hᵐ} ≤ R` starts, at any time `a`, a
solenoidal curve that is continuous in `Hᵐ` on `[a, a + δ]` and satisfies the Duhamel formula.
`Breakdown.SmoothFlow.exists_symbolFlow_of_homBound` in
`NavierStokes.Unforced.Uniqueness.RegGlueAux` repeats this step to continue a solution.

## Motivation

Does a solution on the Fourier side exist for a short time, and how short? This module gives a
solution on an interval whose length depends only on a bound of the `Hᵐ` norm of the data. The
continuation argument of the regularity step repeats this step; the regularity step serves the
chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

A solution on `[a, a + δ]` is a fixed point of the map `Φ` that sends a curve `G` to
`e^{-4π²(t-a)|ξ|²} F₀ + ∫ₐᵗ e^{-4π²(t-s)|ξ|²} N(G(s)) ds`, with `N` the nonlinear term. The fixed
point argument gives a curve `G` with `G(t) = Φ(G)(t)` for almost every `ξ`. The nonlinear term
is a sum of convolutions and depends only on the class of the symbol up to null sets. So
`F = Φ(G)` satisfies `F = Φ(F)` at every frequency, which is the Duhamel formula. It is
solenoidal because the heat factor and the nonlinear term keep the two conditions.

## Main results

* **all** `Breakdown.SmoothFlow.exists_local_varConst`: for `m ≥ 3` and real `R` there is
  `δ > 0` such that for every time `a` and every measurable solenoidal symbol `F₀` with
  `‖F₀‖²_{Hᵐ} ≤ R` there is a curve `F` with `F(a) = F₀` that is continuous in `Hᵐ` on
  `[a, a + δ]`, satisfies the Duhamel formula there and is solenoidal at each time.

## Relations

Uses `Breakdown.SmoothFlow.exists_varConst_fixedPoint` of
`NavierStokes.Unforced.Uniqueness.RegLocalAuxFix` and the lemmas
`Breakdown.SmoothFlow.nonlinSymbol_congr`, `Breakdown.SmoothFlow.isHsCurve_congr` and
`Breakdown.SmoothFlow.varConstMap_solenoidal` of
`NavierStokes.Unforced.Uniqueness.RegLocalAuxSymm`. Used by
`Breakdown.SmoothFlow.exists_symbolFlow_of_homBound` in
`NavierStokes.Unforced.Uniqueness.RegGlueAux`.

## What stays open

Nothing: the statement is proved for all data in the class. It gives the existence of `δ`,
which depends on `m` and `R`, and not its value.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- A solution on the Fourier side exists for a time that depends only on the size of the data. For
`m ≥ 3` and real `R` there is `δ > 0` such that every measurable solenoidal `F₀` with
`‖F₀‖²_{Hᵐ} ≤ R` starts, at any time `a`, a solenoidal curve `F` that is continuous in `Hᵐ` on
`[a, a + δ]` and satisfies the Duhamel formula. The proof takes the fixed point `G` of
`Breakdown.SmoothFlow.exists_varConst_fixedPoint`, which equals `varConstMap a F₀ G` only almost
everywhere, and sets `F = varConstMap a F₀ G`, which satisfies the formula at every `ξ` because the
nonlinear term does not see null sets. -/
theorem exists_local_varConst (m : ℕ) (hm : 3 ≤ m) (R : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (a : ℝ) (F₀ : Space → Coef), AEStronglyMeasurable F₀ volume → IsSolenoidalSymbol F₀ →
      hsNormSq m F₀ ≤ ENNReal.ofReal R →
      ∃ F : ℝ → Space → Coef, F a = F₀ ∧ IsHsCurve m F a (a + δ) ∧
        IsVarConstSymbol F a (a + δ) ∧ ∀ t ∈ Icc a (a + δ), IsSolenoidalSymbol (F t) := by
  obtain ⟨δ, hδ, hfix⟩ := exists_varConst_fixedPoint m hm R
  refine ⟨δ, hδ, fun a F₀ hmeas hsol hR => ?_⟩
  obtain ⟨G, hGc, hGfix, hGconj⟩ := hfix a F₀ hmeas hsol hR
  have hFG : ∀ t ∈ Icc a (a + δ), varConstMap a F₀ G t =ᵐ[volume] G t :=
    fun t ht => (hGfix t ht).symm
  have hsub : ∀ t ∈ Icc a (a + δ), ∀ s ∈ uIcc a t, s ∈ Icc a (a + δ) := by
    intro t ht s hs
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨varConstMap a F₀ G, varConstMap_self a F₀ G, isHsCurve_congr hGc hFG, ?_, ?_⟩
  · intro t ht ξ
    rw [varConstMap_self a F₀ G]
    conv_lhs => rw [varConstMap]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [nonlinSymbol_congr (hFG s (hsub t ht s hs))]
  · intro t ht
    exact varConstMap_solenoidal hsol fun s hs => hGconj s (hsub t ht s hs)

end Breakdown.SmoothFlow
