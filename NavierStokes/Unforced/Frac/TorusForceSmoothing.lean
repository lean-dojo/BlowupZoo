/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Frac.StTorusForce
public import NavierStokes.Unforced.Torus.ForceSmoothing
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The smoothing bound for the fractional heat flow of a force on the torus

## Motivation

The residual of the approximate solution is bounded pointwise, so in `L²` of the cell. The
defect of the mild equation is measured in the space `V`, which has one derivative more.
How much does the fractional heat flow at a time `τ` gain? This module proves the bound
`τ^(-1/(2α))`, the proposition `FracForceSmoothing`. It serves the analogue with fractional
dissipation of the residual estimate of the torus chain (question `unforced`).

## The idea

The squared norm of `fracTorusForce α τ F` in `V` is the sum over `k` of
`weight(k) E(τ, k)² |P_k F̂(k)|²`, with `weight(k) = 1 + 4π²|k|²` and
`E(τ, k) = exp(-(2π|k|)^(2α) τ)`. The elementary inequality
`r² exp(-2 r^(2α) τ) ≤ τ^(-1/α)` gives `weight(k) E(τ, k)² ≤ 2 τ^(-1/α)` for `0 < τ ≤ 1`.
The projection `P_k` is bounded by a constant, and the sum of `|F̂(k)|²` is the integral of
`|F|²` over the cell. Taking square roots gives the exponent `-1/(2α)`.

## Main results

* **all** `Breakdown.Periodic.fracForceSmoothing_of`: for `α > 1`, if `FracTorusHeatAlgebra α`
  and `FracTorusForceAlgebra α` hold, then there is `C > 0` such that for `0 < τ ≤ 1` and
  every continuous periodic `F`,
  `‖fracTorusForce α τ F‖ ≤ C τ^(-1/(2α)) (∫ |F|² over the cell)^(1/2)`
  (`FracForceSmoothing α`).
* **general lemma** `Breakdown.Periodic.FracForceSmoothing.Internal.weight_factor_le`: for `α > 1`
  and `0 < τ ≤ 1`, `weight(k) E(τ, k)² ≤ 2 τ^(-1/α)` for every lattice point `k`.
* and 3 further lemmas.

## Relations

The statement is in `NavierStokes.Unforced.Frac.StTorusForce`. The module imports
`NavierStokes.Unforced.Torus.ForceSmoothing`. `NavierStokes.Unforced.Frac.TorusBlowupExports`
closes the theorem; `Breakdown.Periodic.fracApproxResidualSmall` and
`Breakdown.Periodic.fracForcedPeriodicIsMild_of` take its conclusion as a hypothesis.

The module uses the shared lemmas `PDE.Analysis.sq_mul_exp_neg_le_rpow_neg` of
`PDE.Analysis.Scalar.Powers.Basic`.

## What stays open

Nothing inside the module: the bound holds for every continuous periodic force.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

namespace FracForceSmoothing.Internal

theorem weight_factor_le {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (k : Lattice) :
    weight k * fracLatticeFactor α τ k ^ 2 ≤ 2 * τ ^ (-(1 / α)) := by
  have hα0 : 0 < α := by linarith
  have hr0 : 0 ≤ 2 * π * ‖freq k‖ := by positivity
  have hw : weight k = 1 + (2 * π * ‖freq k‖) ^ 2 := by unfold weight; ring
  have hf : fracLatticeFactor α τ k ^ 2 =
      Real.exp (-(2 * ((2 * π * ‖freq k‖) ^ (2 * α) * τ))) := by
    unfold fracLatticeFactor
    rw [max_eq_left hτ.le, sq, ← Real.exp_add]
    congr 1
    ring
  have hE : Real.exp (-(2 * ((2 * π * ‖freq k‖) ^ (2 * α) * τ))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hz : -(1 / α) ≤ 0 := by
    have : 0 ≤ 1 / α := by positivity
    linarith
  have h1 : 1 ≤ τ ^ (-(1 / α)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ hτ1 hz
  have h2 := sq_mul_exp_neg_le_rpow_neg hα hτ hr0
  rw [hw, hf, add_mul, one_mul]
  linarith

end FracForceSmoothing.Internal

open FracForceSmoothing.Internal in
theorem fracForceSmoothing_of (α : ℝ) (h1 : 1 < α) (_hH : FracTorusHeatAlgebra α)
    (hF : FracTorusForceAlgebra α) : FracForceSmoothing α := by
  refine ⟨3, by norm_num, fun τ hτ hτ1 F hFc hp => ?_⟩
  have hS := ForceSmoothing.Internal.hasSum_sq hFc hp
  have hI : 0 ≤ ∫ x in cell, ‖F x‖ ^ 2 := hS.nonneg fun k => sq_nonneg _
  have hα0 : 0 < α := by linarith
  have hA : 0 ≤ τ ^ (-(1 / α)) := (Real.rpow_pos_of_pos hτ _).le
  have htp : (τ ^ (-(1 / (2 * α)))) ^ 2 = τ ^ (-(1 / α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    congr 1
    push_cast
    field_simp
  have hB : 0 ≤ 3 * τ ^ (-(1 / (2 * α))) * Real.sqrt (∫ x in cell, ‖F x‖ ^ 2) := by positivity
  have hb : ∀ k, weight k * ‖coeff (fracTorusForce α τ F) k‖ ^ 2 ≤
      8 * τ ^ (-(1 / α)) * ‖freqTrCoef F k‖ ^ 2 := by
    intro k
    have hfac : 0 ≤ fracLatticeFactor α τ k := (Real.exp_pos _).le
    have hl := Breakdown.Periodic.Internal.norm_divFree_le k (freqTrCoef F k)
    have hwf := weight_factor_le h1 hτ hτ1 k
    rw [hF.1 τ F k]
    unfold fracTorusForceCoef
    rw [ite_eq_left hτ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hfac]
    calc weight k * (fracLatticeFactor α τ k * ‖divFree k (freqTrCoef F k)‖) ^ 2
        = (weight k * fracLatticeFactor α τ k ^ 2) * ‖divFree k (freqTrCoef F k)‖ ^ 2 := by ring
      _ ≤ (2 * τ ^ (-(1 / α))) * (2 * ‖freqTrCoef F k‖) ^ 2 :=
          mul_le_mul hwf (pow_le_pow_left₀ (norm_nonneg _) hl 2) (by positivity) (by positivity)
      _ = 8 * τ ^ (-(1 / α)) * ‖freqTrCoef F k‖ ^ 2 := by ring
  have hsum : Summable fun k => weight k * ‖coeff (fracTorusForce α τ F) k‖ ^ 2 := by
    have e : (fun k => weight k * ‖coeff (fracTorusForce α τ F) k‖ ^ 2) =
        fun k => ‖((fracTorusForce α τ F : V) : Seq) k‖ ^ 2 := by
      funext k
      exact weight_mul_sq_coeff _ k
    rw [e]
    exact Breakdown.Periodic.Internal.summable_sq _
  have hle : ‖fracTorusForce α τ F‖ ^ 2 ≤
      (3 * τ ^ (-(1 / (2 * α))) * Real.sqrt (∫ x in cell, ‖F x‖ ^ 2)) ^ 2 := by
    rw [norm_sq_eq_tsum, mul_pow, mul_pow, htp, Real.sq_sqrt hI]
    calc ∑' k, weight k * ‖coeff (fracTorusForce α τ F) k‖ ^ 2
        ≤ ∑' k, 8 * τ ^ (-(1 / α)) * ‖freqTrCoef F k‖ ^ 2 :=
          Summable.tsum_le_tsum hb hsum (hS.summable.mul_left _)
      _ = 8 * τ ^ (-(1 / α)) * ∫ x in cell, ‖F x‖ ^ 2 := by rw [tsum_mul_left, hS.tsum_eq]
      _ ≤ 3 ^ 2 * τ ^ (-(1 / α)) * ∫ x in cell, ‖F x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hA) hI
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB two_ne_zero).mp hle

end Breakdown.Periodic
