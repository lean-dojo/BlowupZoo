/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxSymm
public import PDE.Analysis.Complex.Definitions

/-!
# The Duhamel map: its value at the initial time and the solenoidal property

## Motivation

The solution on the Fourier side is a fixed point of the Duhamel map. The fixed point must
start at the datum and must be the symbol of a real divergence-free field at each time. This
module proves both for the map. It serves the local existence step in the regularity of mild
solutions on `ℝ³`, in the analogue with fractional dissipation (question `unforced`).

## The idea

At `t = a` the heat factor is one and the integral is over an empty interval, so the map
returns `F₀`. A symbol is solenoidal if it is orthogonal to `ξ` and `f(-ξ) = conj f(ξ)`. The
nonlinear term is orthogonal to `ξ` by construction, since it is a projection. If `G(s)` is
conjugate symmetric almost everywhere, the convolutions that define the nonlinear term are
conjugate symmetric at every frequency. The heat symbol is real and even. So both terms of
the map keep the two properties.

## Main results

* **all** `Breakdown.SmoothFlow.powerMildMapBasic`: `PowerMildMapBasicStatement α` for every
  `α`: `powerMildMap α a F₀ G a = F₀`; and if `F₀` is solenoidal and `G s` is conjugate
  symmetric almost everywhere for `s` between `a` and `t`, then `powerMildMap α a F₀ G t` is
  solenoidal.
* **all** `Breakdown.SmoothFlow.powerMildMap_self`,
  `Breakdown.SmoothFlow.powerMildMap_solenoidal`: the two parts as separate theorems.

The 5 private declarations are coordinates of the conjugation and of the frequency vector,
the conjugation as an isometry, and the evenness of the heat symbol.

## Relations

`Breakdown.SmoothFlow.PowerMildMapBasicStatement` and `Breakdown.SmoothFlow.powerMildMap` are
defined in `NavierStokes.Unforced.Frac.StSpaceReg`; the module uses
`NavierStokes.Unforced.Uniqueness.RegLocalAuxSymm`. The end theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of
`Breakdown.SmoothFlow.powerFixedPoint_of` and `Breakdown.SmoothFlow.powerLocal_of`.

## What stays open

Nothing: the statement is proved for every `α`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology ComplexConjugate
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

namespace PowerInternal

private def conjVecIsom : Coef →ₗᵢ[ℝ] Coef where
  toLinearMap := conjVec.toLinearMap
  norm_map' z := by
    simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.norm_eq, conjVec_apply, norm_star]

private theorem powerHeatSymbol_neg (α τ : ℝ) (ξ : Space) :
    powerHeatSymbol α τ (-ξ) = powerHeatSymbol α τ ξ := by
  simp only [powerHeatSymbol, norm_neg]

end PowerInternal

open PowerInternal

theorem powerMildMap_self (α a : ℝ) (F₀ : Space → Coef) (G : ℝ → Space → Coef) :
    powerMildMap α a F₀ G a = F₀ := by
  funext ξ
  simp [powerMildMap, powerHeatSymbol]

theorem powerMildMap_solenoidal (α : ℝ) {a : ℝ} {F₀ : Space → Coef} {G : ℝ → Space → Coef}
    {t : ℝ} (h0 : IsSolenoidalSymbol F₀)
    (hG : ∀ s ∈ uIcc a t, ∀ᵐ η ∂volume, G s (-η) = conjVec (G s η)) :
    IsSolenoidalSymbol (powerMildMap α a F₀ G t) := by
  have hr : ∀ r : ℝ, star ((r : ℂ)) = r := fun r => Complex.conj_ofReal r
  intro ξ
  constructor
  · rw [← Freq.inner_freqVec]
    simp only [powerMildMap, inner_add_right, inner_smul_right]
    rw [Freq.inner_freqVec, (h0 ξ).1, mul_zero, zero_add]
    by_cases hi : IntervalIntegrable
        (fun s => ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (G s) ξ) volume a t
    · have hc := (innerSL ℂ (freqVec ξ)).intervalIntegral_comp_comm hi
      change (innerSL ℂ (freqVec ξ)) _ = 0
      rw [← hc]
      simp [Freq.inner_freqVec, nonlinSymbol_div]
    · rw [intervalIntegral.integral_undef hi, inner_zero_right]
  · simp only [powerMildMap, powerHeatSymbol_neg, map_add]
    congr 1
    · rw [(h0 ξ).2]
      ext i
      simp only [conjVec_apply, PiLp.smul_apply, smul_eq_mul, star_mul', hr]
    · have : ∀ s ∈ uIcc a t, ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) •
          nonlinSymbol (G s) (-ξ) = conjVecIsom (((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) •
          nonlinSymbol (G s) ξ) := by
        intro s hs
        rw [nonlinSymbol_neg (hG s hs)]
        ext i
        change _ = conjVec _ i
        simp only [conjVec_apply, PiLp.smul_apply, smul_eq_mul, star_mul', hr]
      rw [intervalIntegral.integral_congr this, LinearIsometry.intervalIntegral_comp_comm]
      rfl

theorem powerMildMapBasic (α : ℝ) : PowerMildMapBasicStatement α :=
  ⟨powerMildMap_self α, fun _ _ _ _ h0 hG => powerMildMap_solenoidal α h0 hG⟩

end Breakdown.SmoothFlow
