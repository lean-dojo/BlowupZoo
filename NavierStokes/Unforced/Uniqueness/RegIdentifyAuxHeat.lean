/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegEmbed
public import PDE.Analysis.Complex.Definitions

/-!
# The heat semigroup of the mild framework is multiplication by the heat factor

The heat semigroup of the Hilbert space `X` of the mild framework acts on an element of `X`, seen as
a function of the frequency, as multiplication by the heat factor.
`Breakdown.SmoothFlow.coe_heatX_ae` says: if `HeatSemigroup` and `FieldOpRealized` hold, then for
every real `t` and every `x` in `X`, `heatX t x` equals `e^{-4π² max(t, 0) |ξ|²} x(ξ)` for almost
every `ξ`. `NavierStokes.Unforced.Uniqueness.RegIdentify` and
`NavierStokes.Unforced.Uniqueness.RegIdentifyAux` use it.

## Motivation

The mild equation applies the heat semigroup of the Hilbert space `X` to the initial value. This
module records what the semigroup does to an element of `X` seen as a function of the frequency.
It serves the identification of the Fourier solution with the mild solution, in the regularity
step of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

`X` is a closed subspace of `L²(ℝ³; ℂ³)`. The proposition `HeatSemigroup` contains the fact that
the heat operator on `X` is the restriction of the heat operator on `L²`. The proposition
`FieldOpRealized` says that a multiplier operator with a bounded measurable symbol multiplies by
its symbol almost everywhere. The symbol of the heat operator is `e^{-4π² max(t, 0) |ξ|²}`, which
is at most one.

## Main results

* **all** `Breakdown.SmoothFlow.coe_heatX_ae`: assume `HeatSemigroup` and `FieldOpRealized`.
  For every real `t` and every `x` in `X`, the heat operator at time `t` applied to `x` equals
  `e^{-4π² max(t, 0) |ξ|²} x(ξ)` for almost every `ξ`.

## Relations

Uses the definitions `Breakdown.Freq.heatX` and `Breakdown.Freq.heatFactor` of
`NavierStokes.Unforced.FreqTr.Basic`. Used by `NavierStokes.Unforced.Uniqueness.RegIdentify`,
`NavierStokes.Unforced.Uniqueness.RegIdentifyAux` and
`NavierStokes.Unforced.CertTorus.DuhamelSymbolOfBilinSymbol`.

## What stays open

`HeatSemigroup` and `FieldOpRealized` are hypotheses here; the folder `FreqTr` proves them.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- If `HeatSemigroup` and `FieldOpRealized` hold, `heatX t x` equals `e^(-4π² max(t, 0) |ξ|²) x(ξ)`
for almost every `ξ`, for every real `t` and `x` in `X`. `HeatSemigroup` lists the semigroup
properties of `heatX` and its agreement with `heatL2`, and `FieldOpRealized` says that
`(fieldOp E F f) ξ = F ξ (f (E ξ))` almost everywhere when `F` is bounded and measurable. -/
theorem coe_heatX_ae (hH : HeatSemigroup) (hR : FieldOpRealized) (t : ℝ) (x : X) :
    ((heatX t x : X) : Space → Coef) =ᵐ[volume]
      fun ξ => ((heatFactor t ξ : ℝ) : ℂ) • ((x : X) : Space → Coef) ξ := by
  have hc : Continuous fun ξ : Space => heatFactor t ξ := by
    unfold heatFactor
    fun_prop
  have hreal := hR (ContinuousLinearEquiv.refl ℝ Space)
    (fun ξ => heatFactor t ξ • ContinuousLinearMap.id ℝ Coef) 1
    (hc.smul continuous_const).aestronglyMeasurable (fun ξ => by
      refine (norm_smul_le _ _).trans ?_
      have h1 : ‖heatFactor t ξ‖ ≤ 1 := by
        rw [Real.norm_eq_abs, heatFactor, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_one_iff.2 ?_
        have : 0 ≤ 4 * π ^ 2 * max t 0 * ‖ξ‖ ^ 2 := by positivity
        linarith
      calc ‖heatFactor t ξ‖ * ‖ContinuousLinearMap.id ℝ Coef‖ ≤ 1 * 1 :=
            mul_le_mul h1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have e := hH.2.2.2.2.2 t x
  have h2 := hreal (x : L2C)
  rw [e]
  filter_upwards [h2] with ξ hξ
  rw [Complex.coe_smul]
  exact hξ

end Breakdown.SmoothFlow
