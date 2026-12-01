/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Frac.StSpaceReg
public import PDE.Analysis.MeasureTheory.IntervalIntegral
public import PDE.Analysis.Scalar.Powers

/-!
# The fractional heat symbol: positivity, continuity and a bound of its time integral

## Motivation

The local existence proof estimates the Duhamel integral `∫ e^{-(t-s)L} N(s) ds` with
`L = (2π|ξ|)^{2α}` and must gain one power of `|ξ|` from the heat factor. This module proves
the scalar bound behind that gain. It serves the local existence step in the regularity of
mild solutions on `ℝ³`, in the analogue with fractional dissipation (question `unforced`).

## The idea

`∫₀ʰ e^{-uL} du = (1 - e^{-hL})/L ≤ min(h, 1/L)`. Multiplying by `|ξ|` and using
`L = (2π|ξ|)^{2α}` gives `|ξ| min(h, 1/L) ≤ (1 + (2π)^{-2α}) h^{1-1/(2α)}`: for small `|ξ|` use
`h`, for large `|ξ|` use `1/L`, and the two regimes meet where `h L = 1`. With the trivial
bound `h` for the factor one, `(1 + |ξ|) ∫ ≤ h + C h^{1-1/(2α)}`.

## Main results

* **general lemma** `Breakdown.SmoothFlow.powerHeatBasic`: for `α > 1`, `PowerHeatBasicStatement α`:
  `powerHeatSymbol α t ξ ≥ 0`; `s ↦ powerHeatSymbol α (t - s) ξ` is continuous; and there is
  `C ≥ 0` with `(1 + ‖ξ‖) ∫ powerHeatSymbol α (t - s) ξ ds ≤ (t - T) + C (t - T)^{1-1/(2α)}`,
  the integral over `s` from `T` to `t`, for all `T ≤ t` and `ξ`. The proof gives
  `C = 1 + (2π)^{-2α}`.

The 2 private declarations are the integral of an exponential and the bound of
`x min(h, (2πx)^{-2α})`.

## Relations

`Breakdown.SmoothFlow.PowerHeatBasicStatement` is defined in
`NavierStokes.Unforced.Frac.StSpaceReg`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of
`Breakdown.SmoothFlow.powerMildMapEst_of` and
`Breakdown.SmoothFlow.powerMildIntegralCurve`.

## What stays open

Nothing: the statement is proved for every `α > 1`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow.PowerInternal

end Breakdown.SmoothFlow.PowerInternal

namespace Breakdown.SmoothFlow

open Breakdown.SmoothFlow.PowerInternal

theorem powerHeatBasic (α : ℝ) (hα : 1 < α) : PowerHeatBasicStatement α := by
  refine ⟨fun t ξ => Real.exp_nonneg _, fun t ξ => by unfold powerHeatSymbol; fun_prop, ?_⟩
  refine ⟨1 + (2 * π) ^ (-(2 * α)), by positivity, fun T t hTt ξ => ?_⟩
  have hsub : ∫ s in T..t, powerHeatSymbol α (t - s) ξ =
      ∫ u in (0 : ℝ)..(t - T), powerHeatSymbol α u ξ := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => powerHeatSymbol α u ξ) t]
    simp
  rw [hsub]
  set h := t - T with hh
  have h0 : 0 ≤ h := by rw [hh]; linarith
  have hC0 : 0 ≤ (1 + (2 * π) ^ (-(2 * α))) * h ^ (1 - 1 / (2 * α)) := by positivity
  rcases eq_or_lt_of_le h0 with hz | hpos
  · rw [← hz] at hC0 ⊢
    rw [intervalIntegral.integral_same, mul_zero]
    linarith
  rcases eq_or_lt_of_le (norm_nonneg ξ) with hxz | hxp
  · have hone : ∀ u, powerHeatSymbol α u ξ = 1 := fun u => by
      unfold powerHeatSymbol
      rw [← hxz, mul_zero, Real.zero_rpow (by linarith : (2 * α) ≠ 0)]
      simp
    simp only [hone, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    rw [← hxz]
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, k = (2 * π * ‖ξ‖) ^ (2 * α) := ⟨_, rfl⟩
    have hkp : 0 < k := by rw [hk]; positivity
    have hform : ∀ u, powerHeatSymbol α u ξ = Real.exp ((-k) * u) := fun u => by
      rw [hk]
      unfold powerHeatSymbol
      congr 1
      ring
    simp only [hform]
    rw [integral_exp_neg_mul hkp]
    set I := (1 - Real.exp (-(k * h))) / k with hI
    have hI1 : I ≤ h := by
      rw [hI, div_le_iff₀ hkp]
      have := Real.add_one_le_exp (-(k * h))
      linarith
    have hI2 : I ≤ 1 / k := by
      rw [hI]
      gcongr
      have := Real.exp_pos (-(k * h))
      linarith
    have hI2' : I ≤ 1 / (2 * π * ‖ξ‖) ^ (2 * α) := by rw [← hk]; exact hI2
    have hxI : ‖ξ‖ * I ≤ (1 + (2 * π) ^ (-(2 * α))) * h ^ (1 - 1 / (2 * α)) :=
      (mul_le_mul_of_nonneg_left (le_min hI1 hI2') hxp.le).trans (mul_min_div_rpow_le_mul_rpow hα hxp hpos)
    have hexpand : (1 + ‖ξ‖) * I = I + ‖ξ‖ * I := by ring
    rw [hexpand]
    linarith

end Breakdown.SmoothFlow
