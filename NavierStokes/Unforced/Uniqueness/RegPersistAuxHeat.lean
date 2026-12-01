/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Uniqueness.RegPersistAuxDefs
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The heat factor absorbs one and a half derivatives at the cost of `τ^{-3/2}`

## Motivation

The gain of half a derivative in the Duhamel integral comes from the heat factor. This module
states the inequality for the heat factor that the gain uses. It serves the persistence of
regularity in the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

For `v ≥ 0` and a natural number `n`, `vⁿ e^{-v} ≤ n!`. This bounds powers of `τ |ξ|²` times
the heat factor. Applied to the square of the left side, with `x = |ξ|²`, it gives
`x² (1 + x) e^{-16π² τ x} τ³ ≤ 2 |T| + 7` for `0 < τ ≤ T`. Taking square roots gives the
statement.

## Main results

* **general lemma** `Breakdown.SmoothFlow.heatSymbol_gain_le`: for every `T` there is `C` such that
  for `0 < τ ≤ T` and every `ξ`, `|ξ|² (1 + |ξ|²)^{1/2} e^{-8π² τ |ξ|²} ≤ C τ^{-3/2}`.

## Relations

Uses the definition `Breakdown.SmoothFlow.heatSymbol` through
`NavierStokes.Unforced.Uniqueness.RegPersistAuxDefs`. Used by
`Breakdown.SmoothFlow.fracNormSq_varConst_gain` in
`NavierStokes.Unforced.Uniqueness.RegPersistAuxGain`.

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

/-- For every `T` there is `C` such that for `0 < τ ≤ T` and every `ξ`,
`|ξ|² (1 + |ξ|²)^{1/2} e^{-8π² τ |ξ|²} ≤ C τ^{-3/2}`. -/
theorem heatSymbol_gain_le (T : ℝ) : ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → τ ≤ T → ∀ ξ : Space,
    ‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * heatSymbol τ ξ ^ 2 ≤ C * τ ^ (-(3 / 2) : ℝ) := by
  refine ⟨2 * |T| + 7, fun τ hτ hτT ξ => ?_⟩
  have hP : ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = 1 + ‖ξ‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hQ : (τ ^ (-(3 / 2) : ℝ)) ^ 2 = (τ ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le,
      show (-(3 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hτ.le,
      Real.rpow_natCast]
  have hH : (heatSymbol τ ξ ^ 2) ^ 2 = Real.exp (-(16 * π ^ 2 * τ * ‖ξ‖ ^ 2)) := by
    unfold heatSymbol
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hL0 : 0 ≤ ‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * heatSymbol τ ξ ^ 2 := by positivity
  have hR0 : 0 ≤ (2 * |T| + 7) * τ ^ (-(3 / 2) : ℝ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hτ.le _)
  rw [← pow_le_pow_iff_left₀ hL0 hR0 two_ne_zero, mul_pow, mul_pow, mul_pow, hP, hQ, hH,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (‖ξ‖ ^ 2) ^ 2 * (1 + ‖ξ‖ ^ 2) * Real.exp (-(16 * π ^ 2 * τ * ‖ξ‖ ^ 2)) * τ ^ 3
      ≤ 2 * |T| + 7 := sq_mul_exp_neg_mul_pow_le hτ hτT (by positivity)
    _ ≤ (2 * |T| + 7) ^ 2 := by nlinarith [abs_nonneg T]

end Breakdown.SmoothFlow
