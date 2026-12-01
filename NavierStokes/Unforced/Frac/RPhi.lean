/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Frac.StRealize
public import NavierStokes.Unforced.FreqTr.Phi
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The test operator of the fractional bilinear term: bounds in `L²` and `L⁶`

## Motivation

The bilinear term in `Freq.X` is defined by testing the advection term against
`fracPhiX α τ ψ`, the field with the symbol `2π|ξ| e^{-τ(2π|ξ|)^{2α}} ψ̂`. The bound
`τ^{-3/(4α)}` of the bilinear term needs the size of this field in `L²` and in `L⁶`. This
module proves the two bounds. It serves the realization of the fractional equations, in the
analogue with fractional dissipation (question `unforced`).

## The idea

For `y ≥ 0`, `τ > 0` and `0 ≤ g ≤ 1`, `y^g e^{-τy} ≤ τ^{-g}`. With `y = (2π|ξ|)^{2α}` and
`g = 1/(2α)` the multiplier of the test operator is at most `τ^{-1/(2α)}`, which bounds the
`L²` norm by Plancherel's theorem. With `g = 1/α` the multiplier `4π²|ξ|² e^{-τy}` is at most
`τ^{-1/α}`; it defines the element `h` of `X` with `h = -Δ(fracHeatX α τ ψ)` on the Fourier
side. The test field is the velocity of `h`, because the velocity inverts the multiplier
`2π|ξ|`. The Sobolev inequality, in the form of the bounded map `velocity` from `X` to `L⁶`,
gives the `L⁶` bound.

## Main results

* **all** `Breakdown.Freq.fracPhiBoundsVelocity`: for `α > 1`, `FracHeatSemigroup α` implies
  `FracPhiBounds α` (there is `C` such that for `τ > 0` and `ψ` in `X`, `fracPhiX α τ ψ` is in
  `L⁶`, its `L²` norm is at most `C τ^{-1/(2α)} ‖ψ‖` and its `L⁶` norm is at most
  `C τ^{-1/α} ‖ψ‖`) and `FracPhiVelocity α` (if `IsSspOf (fracHeatX α τ ψ) h`, then
  `fracPhiX α τ ψ` is the velocity of `h` almost everywhere).
* **general lemma** `Breakdown.FracInternal.PhiBound.fracPhiFactor_le`: for `α > 1` and `τ > 0`,
  `|fracPhiFactor α τ ξ| ≤ τ^{-1/(2α)}`.
* **general lemma** `Breakdown.FracInternal.PhiBound.sqFracHeat_le`: for `α > 1` and `τ > 0`,
  `|sspFactor ξ * fracHeatFactor α τ ξ| ≤ τ^{-1/α}`.

The other 9 public declarations are two auxiliary inequalities for powers, nonnegativity and
continuity of the three multipliers, and the bound of the heat factor by one.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StRealize`; the module uses
`NavierStokes.Unforced.FreqTr.Phi`. The theorem is closed in
`NavierStokes.Unforced.Frac.RExports` as `Breakdown.Freq.fracPhi_holds`;
`fracPhiFactor_le` is also used by `NavierStokes.Unforced.Frac.TorusCompareHeatSolenoidal`.

The module uses the shared lemmas `PDE.Analysis.rpow_mul_exp_neg_mul_le_rpow` of
`PDE.Analysis.Scalar.Powers.Basic`.

## What stays open

Nothing beyond `Breakdown.Freq.FracHeatSemigroup`, which `Breakdown.Freq.fracHeatSemigroup`
proves.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracInternal.PhiBound

open Breakdown.Freq

theorem continuous_rpowNorm {α : ℝ} (hα : 0 ≤ α) :
    Continuous (fun ξ : Space => (2 * π * ‖ξ‖) ^ (2 * α)) :=
  (continuous_const.mul continuous_norm).rpow_const (fun _ => Or.inr (by linarith))

theorem fracPhiFactor_le {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (ξ : Space) :
    |fracPhiFactor α τ ξ| ≤ τ ^ (-(1 / (2 * α))) := by
  have hr : 0 ≤ 2 * π * ‖ξ‖ := by positivity
  have h2 : (2 * α) ≠ 0 := (by linarith : (0 : ℝ) < 2 * α).ne'
  have e : fracPhiFactor α τ ξ = ((2 * π * ‖ξ‖) ^ (2 * α)) ^ (1 / (2 * α)) *
      Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α))) := by
    unfold fracPhiFactor
    rw [← Real.rpow_mul hr, mul_one_div_cancel h2, Real.rpow_one]
  rw [abs_of_nonneg (Freq.fracPhiFactor_nonneg α τ ξ), e]
  apply rpow_mul_exp_neg_mul_le_rpow (Real.rpow_nonneg hr _) hτ (div_nonneg zero_le_one (by linarith))
  rw [div_le_one (by linarith)]
  linarith

theorem sqFracHeat_nonneg (α τ : ℝ) (ξ : Space) : 0 ≤ sspFactor ξ * fracHeatFactor α τ ξ := by
  unfold sspFactor fracHeatFactor
  positivity

theorem sqFracHeat_le {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (ξ : Space) :
    |sspFactor ξ * fracHeatFactor α τ ξ| ≤ τ ^ (-(1 / α)) := by
  have hr : 0 ≤ 2 * π * ‖ξ‖ := by positivity
  have ha : α ≠ 0 := (by linarith : (0 : ℝ) < α).ne'
  have e2 : 2 * α * (1 / α) = (2 : ℝ) := by field_simp
  have e : sspFactor ξ * fracHeatFactor α τ ξ = ((2 * π * ‖ξ‖) ^ (2 * α)) ^ (1 / α) *
      Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α))) := by
    unfold sspFactor fracHeatFactor
    rw [max_eq_left hτ.le, ← Real.rpow_mul hr, e2, Real.rpow_two]
    ring
  rw [abs_of_nonneg (sqFracHeat_nonneg α τ ξ), e]
  apply rpow_mul_exp_neg_mul_le_rpow (Real.rpow_nonneg hr _) hτ (div_nonneg zero_le_one (by linarith))
  rw [div_le_one (by linarith)]
  linarith

theorem continuous_fracPhiFactor {α : ℝ} (hα : 0 ≤ α) (τ : ℝ) : Continuous (fracPhiFactor α τ) := by
  unfold fracPhiFactor
  exact (continuous_const.mul continuous_norm).mul
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_rpowNorm hα)).neg))

theorem continuous_fracHeatFactor {α : ℝ} (hα : 0 ≤ α) (τ : ℝ) :
    Continuous (fracHeatFactor α τ) := by
  unfold fracHeatFactor
  exact Real.continuous_exp.comp ((continuous_const.mul (continuous_rpowNorm hα)).neg)

theorem continuous_sqFracHeat {α : ℝ} (hα : 0 ≤ α) (τ : ℝ) :
    Continuous (fun ξ => sspFactor ξ * fracHeatFactor α τ ξ) := by
  have h := continuous_fracHeatFactor hα τ
  unfold sspFactor
  exact (continuous_const.mul (continuous_norm.pow 2)).mul h

end Breakdown.FracInternal.PhiBound

namespace Breakdown.Freq

open Breakdown.FracInternal.PhiBound Internal.Phi in
theorem fracPhiBoundsVelocity (α : ℝ) (hα : 1 < α) (h1 : FracHeatSemigroup α) :
    FracPhiBounds α ∧ FracPhiVelocity α := by
  have h0 : (0 : ℝ) ≤ α := by linarith
  have hF := Breakdown.Freq.fieldOpRealized
  have hheat : ∀ τ (ψ : X), ((fracHeatX α τ ψ : X) : L2C) =ᵐ[volume]
      fun ξ => fracHeatFactor α τ ξ • (ψ : L2C) ξ := by
    intro τ ψ
    rw [h1.2.2.2.2.2 τ ψ]
    exact scalar_ae hF (continuous_fracHeatFactor h0 τ) (heatF_le α τ) (ψ : L2C)
  have hvel : FracPhiVelocity α := by
    intro τ hτ ψ h hssp
    have hgmem := scalarOp_mem hF (continuous_fracPhiFactor h0 τ) (fracPhiFactor_le hα hτ)
      (fun ξ => by simp [fracPhiFactor]) ψ.2
    have hg : IsHalfSspOf ⟨_, hgmem⟩ h := by
      unfold IsHalfSspOf
      filter_upwards [hssp, hheat τ ψ,
        scalar_ae hF (continuous_fracPhiFactor h0 τ) (fracPhiFactor_le hα hτ) (ψ : L2C)]
        with ξ e1 e2 e3
      rw [e1, e2, e3, smul_smul, smul_smul]
      congr 1
      unfold sspFactor fracHeatFactor fracPhiFactor
      rw [max_eq_left hτ.le]
      ring
    exact (velocityInverts_holds _ h hg).symm
  refine ⟨⟨‖toPhys‖ + ‖velocity‖ + 1, fun τ hτ ψ => ?_⟩, hvel⟩
  have hmem := scalarOp_mem hF (continuous_sqFracHeat h0 τ) (sqFracHeat_le hα hτ)
    (fun ξ => by simp [sspFactor, fracHeatFactor]) ψ.2
  have hssp : IsSspOf (fracHeatX α τ ψ) ⟨_, hmem⟩ := by
    unfold IsSspOf
    filter_upwards [hheat τ ψ,
      scalar_ae hF (continuous_sqFracHeat h0 τ) (sqFracHeat_le hα hτ) (ψ : L2C)] with ξ e1 e2
    rw [e2, e1, smul_smul]
  have hae := hvel τ hτ ψ _ hssp
  have hXn := scalarOp_norm_le hF (continuous_sqFracHeat h0 τ) (sqFracHeat_le hα hτ) (ψ : L2C)
  have hPn := scalarOp_norm_le hF (continuous_fracPhiFactor h0 τ) (fracPhiFactor_le hα hτ)
    (ψ : L2C)
  have hψ : 0 ≤ ‖ψ‖ := norm_nonneg _
  have hk : 0 ≤ τ ^ (-(1 / (2 * α))) := Real.rpow_nonneg hτ.le _
  have hi : 0 ≤ τ ^ (-(1 / α)) := Real.rpow_nonneg hτ.le _
  have hT : 0 ≤ ‖toPhys‖ := norm_nonneg _
  have hV : 0 ≤ ‖velocity‖ := norm_nonneg _
  refine ⟨(Lp.memLp _).ae_eq hae.symm, ?_, ?_⟩
  · rw [← Lp.norm_def]
    have e : fracPhiX α τ ψ = toPhys (fieldOp id
      (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef) (ψ : L2C)) := rfl
    rw [e]
    calc ‖toPhys (fieldOp id (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef)
          (ψ : L2C))‖
        ≤ ‖toPhys‖ * ‖fieldOp id (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef)
          (ψ : L2C)‖ := toPhys.le_opNorm _
      _ ≤ ‖toPhys‖ * (τ ^ (-(1 / (2 * α))) * ‖ψ‖) := mul_le_mul_of_nonneg_left hPn hT
      _ ≤ (‖toPhys‖ + ‖velocity‖ + 1) * τ ^ (-(1 / (2 * α))) * ‖ψ‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hk hψ)
  · rw [eLpNorm_congr_ae hae, ← Lp.norm_def]
    calc ‖velocity ⟨_, hmem⟩‖ ≤ ‖velocity‖ * ‖(⟨_, hmem⟩ : X)‖ := velocity.le_opNorm _
      _ ≤ ‖velocity‖ * (τ ^ (-(1 / α)) * ‖ψ‖) := mul_le_mul_of_nonneg_left hXn hV
      _ ≤ (‖toPhys‖ + ‖velocity‖ + 1) * τ ^ (-(1 / α)) * ‖ψ‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hi hψ)

end Breakdown.Freq
