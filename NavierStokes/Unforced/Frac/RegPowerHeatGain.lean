/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
import PDE.Analysis.Scalar.Powers

/-!
# The smoothing bound of the fractional heat symbol

## Motivation

Higher regularity of the solution on the Fourier side is obtained by gaining half a
derivative at a time from the heat factor. The gain costs a negative power of the elapsed
time. This module proves the scalar bound. It serves the persistence of regularity of mild
solutions on `ℝ³`, in the analogue with fractional dissipation (question `unforced`).

## The idea

For `s ≥ 0` and `q > 0`, `s^q ≤ q^q e^s`. With `q = 3/(2α)` and `s = τ a^{2α}` this gives
`a³ e^{-τ a^{2α}} ≤ q^q τ^{-q}`. The weight `|ξ|² (1 + |ξ|²)^{1/2}` is at most a constant plus
a multiple of `a³` with `a = 2π|ξ|`, and the square of the heat symbol is at most the heat
symbol. For `τ ≤ T` the constant part is absorbed by `T^q τ^{-q}`.

## Main results

* **general lemma** `Breakdown.SmoothFlow.powerHeatGain`: for `α > 1`, `PowerHeatGainStatement α`:
  for every `T` there is `C` with `‖ξ‖² (1 + ‖ξ‖²)^{1/2} powerHeatSymbol α τ ξ ² ≤ C τ^{-3/(2α)}`
  for `0 < τ ≤ T` and all `ξ`.

## Relations

`Breakdown.SmoothFlow.PowerHeatGainStatement` is defined in
`NavierStokes.Unforced.Frac.StSpaceReg`. The end theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of
`Breakdown.SmoothFlow.powerMildGain_of`; `gainRpowLeMulExp` is used by
`NavierStokes.Unforced.FracCert.SmoothMomentStepAux`.

The module uses the shared lemmas `PDE.Analysis.rpow_le_rpow_self_mul_exp` and
`PDE.Analysis.cube_mul_exp_neg_mul_rpow_le` of `PDE.Analysis.Scalar.Powers`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow.PowerInternal

end Breakdown.SmoothFlow.PowerInternal

namespace Breakdown.SmoothFlow

open Breakdown.SmoothFlow.PowerInternal

theorem powerHeatGain (α : ℝ) (hα : 1 < α) : PowerHeatGainStatement α := by
  intro T
  set q := 3 / (2 * α) with hqdef
  have hα0 : 0 < α := by linarith
  have hq : 0 < q := by positivity
  have h3 : 2 * α * q = 3 := by rw [hqdef]; field_simp
  refine ⟨T ^ q + 2 * q ^ q, ?_⟩
  intro τ hτ hτT ξ
  set x := ‖ξ‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg ξ
  set a := 2 * π * x with ha
  have ha0 : 0 ≤ a := by positivity
  have hxa : x ≤ a := by
    have := Real.pi_gt_three
    rw [ha]; nlinarith
  set E := Real.exp (-(τ * a ^ (2 * α))) with hE
  have hsym : powerHeatSymbol α τ ξ = E := rfl
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := by
    rw [hE, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hτ.le (Real.rpow_nonneg ha0 _)
  have hE2 : E ^ 2 ≤ E := by nlinarith
  have hsq : (1 + x ^ 2) ^ (1 / 2 : ℝ) ≤ 1 + x := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (1 + x ^ 2) ≤ Real.sqrt ((1 + x) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + x := Real.sqrt_sq (by linarith)
  have hpoly : x ^ 2 * (1 + x) ≤ 1 + 2 * x ^ 3 := by
    rcases le_total x 1 with h | h
    · have : x ^ 2 ≤ 1 := pow_le_one₀ hx0 h
      nlinarith [pow_nonneg hx0 3]
    · nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 h)]
  have hx3 : x ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hx0 hxa 3
  have hcube : a ^ 3 * E ≤ q ^ q * τ ^ (-q) := cube_mul_exp_neg_mul_rpow_le hq h3 hτ ha0
  have hT1 : 1 ≤ T ^ q * τ ^ (-q) := by
    have hT : 0 < T := lt_of_lt_of_le hτ hτT
    rw [Real.rpow_neg hτ.le, ← div_eq_mul_inv, ← Real.div_rpow hT.le hτ.le]
    exact Real.one_le_rpow (by rw [le_div_iff₀ hτ]; linarith) hq.le
  have h1 : x ^ 2 * (1 + x ^ 2) ^ (1 / 2 : ℝ) * E ^ 2 ≤ x ^ 2 * (1 + x) * E := by
    calc x ^ 2 * (1 + x ^ 2) ^ (1 / 2 : ℝ) * E ^ 2 ≤ x ^ 2 * (1 + x) * E ^ 2 := by gcongr
      _ ≤ x ^ 2 * (1 + x) * E := mul_le_mul_of_nonneg_left hE2 (by positivity)
  have hP : x ^ 2 * (1 + x) * E ≤ (1 + 2 * x ^ 3) * E := mul_le_mul_of_nonneg_right hpoly hE0.le
  have hxE : x ^ 3 * E ≤ a ^ 3 * E := mul_le_mul_of_nonneg_right hx3 hE0.le
  rw [hsym]
  calc x ^ 2 * (1 + x ^ 2) ^ (1 / 2 : ℝ) * E ^ 2 ≤ x ^ 2 * (1 + x) * E := h1
    _ ≤ (T ^ q + 2 * q ^ q) * τ ^ (-q) := by nlinarith

end Breakdown.SmoothFlow
