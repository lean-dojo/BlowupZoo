/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Uniqueness.RegAprioriAuxMildPart3
public import NavierStokes.Unforced.Uniqueness.RegAprioriAuxMildPart4
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# The Duhamel formula as an integral inequality for the `Hᵐ` norm

The weighted `L²` norm of the Duhamel formula, with Minkowski's integral inequality in time, gives
an inequality for the `Hᵐ` norm of a solution on the Fourier side. The main result is
`Breakdown.SmoothFlow.hsNormSq_sqrt_mild_le`: for `m ≥ 3` there is `C` with `‖F(t)‖_{Hᵐ} ≤
‖F(0)‖_{Hᵐ} + C ∫₀ᵗ (t - s)^{-1/2} ‖F(s)‖_{L¹} ‖F(s)‖_{Hᵐ} ds` for every `t` in `[0, T]`.
`Breakdown.SmoothFlow.hsNormSq_apriori` closes this inequality, and
`NavierStokes.Unforced.Frac.RegPowerMild` reuses
`Breakdown.SmoothFlow.lintegral_weighted_const_mul_sq`.

## Motivation

How does the Sobolev norm of a solution at time `t` depend on its norm at earlier times? This
module turns the Duhamel formula into an inequality for the norm, which the a priori estimate
closes. It serves the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

At each frequency the Duhamel formula gives
`|F(t, ξ)| ≤ |F(0, ξ)| + c ∫₀ᵗ (t - s)^{-1/2} S(F(s))(ξ) ds`, where `S(f)` is the sum of the
absolute values of the convolutions of the components of `f`. Take the `L²` norm with the weight
`(1 + |ξ|²)ᵐ`. Minkowski's integral inequality moves the norm inside the integral in time, and
the weighted norm of `S(f)` is at most `C ‖f‖_{L¹} ‖f‖_{Hᵐ}`.

## Main results

* **all** `Breakdown.SmoothFlow.hsNormSq_sqrt_mild_le`: for `m ≥ 3` there is `C` such that for
  every `T` and every curve `F` that is continuous in `Hᵐ` on `[0, T]`, satisfies the Duhamel
  formula and is solenoidal at each time, and for every `t` in `[0, T]`,
  `‖F(t)‖_{Hᵐ} ≤ ‖F(0)‖_{Hᵐ} + C ∫₀ᵗ (t - s)^{-1/2} ‖F(s)‖_{L¹} ‖F(s)‖_{Hᵐ} ds`.

## Relations

Uses `Breakdown.SmoothFlow.enorm_mild_le`,
`PDE.Analysis.lintegral_weighted_add_lintegral_sq_le`,
`Breakdown.SmoothFlow.convEnormSum_weighted_le` and
`Breakdown.SmoothFlow.aemeasurable_convEnormSum_curve` of the four modules
`RegAprioriAuxMildPart1` to `RegAprioriAuxMildPart4`. Used by
`Breakdown.SmoothFlow.hsNormSq_apriori` in `NavierStokes.Unforced.Uniqueness.RegApriori`;
`NavierStokes.Unforced.Frac.RegPowerMild` imports the module.

## What stays open

Nothing beyond the hypotheses on the curve. The statement gives the existence of the constant
`C`, which depends on `m`, and not its value.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

theorem lintegral_weighted_const_mul_sq (w k : Space → ℝ≥0∞) (A : ℝ≥0∞) (hA : A ≠ ⊤) :
    (∫⁻ ξ, w ξ * (A * k ξ) ^ 2) ^ (1 / 2 : ℝ) = A * (∫⁻ ξ, w ξ * k ξ ^ 2) ^ (1 / 2 : ℝ) := by
  have e : ∀ ξ, w ξ * (A * k ξ) ^ 2 = A ^ 2 * (w ξ * k ξ ^ 2) := fun ξ => by ring
  simp_rw [e]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hA),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- The `Hᵐ` norm at time `t` is at most the initial norm plus a Duhamel integral of the earlier
norms. In full: for `m ≥ 3` there is `C` such that for every `T`, every curve `F` that is continuous
in `Hᵐ` on `[0, T]`, satisfies the Duhamel formula and is solenoidal at each time, and every `t` in
`[0, T]`, `‖F(t)‖_{Hᵐ} ≤ ‖F(0)‖_{Hᵐ} + C ∫₀ᵗ (t - s)^{-1/2} ‖F(s)‖_{L¹} ‖F(s)‖_{Hᵐ} ds`. The proof
takes the bound at each frequency from `Breakdown.SmoothFlow.enorm_mild_le`, moves the weighted norm
inside the time integral with `PDE.Analysis.lintegral_weighted_add_lintegral_sq_le`, and bounds the
convolution sums with `Breakdown.SmoothFlow.convEnormSum_weighted_le`. -/
theorem hsNormSq_sqrt_mild_le (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ,
    ∀ (T : ℝ) (F : ℝ → Space → Coef), IsHsCurve m F 0 T → IsVarConstSymbol F 0 T →
      (∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) → ∀ t ∈ Icc 0 T,
      hsNormSq m (F t) ^ (1 / 2 : ℝ) ≤ hsNormSq m (F 0) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal C * ∫⁻ s in Ioo 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) *
          freqL1Norm (F s) * hsNormSq m (F s) ^ (1 / 2 : ℝ) := by
  obtain ⟨c, hc0, hc⟩ := enorm_mild_le m hm
  obtain ⟨CY, hCY0, hY⟩ := convEnormSum_weighted_le m
  refine ⟨c * CY, fun T F hF hD hS t ht => ?_⟩
  have hpt := hc T F t hF hD hS ht
  have hw : Measurable fun ξ : Space => ENNReal.ofReal (hsWeight m ξ) := by
    unfold hsWeight
    fun_prop
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have ha : AEMeasurable (fun ξ => ‖F 0 ξ‖ₑ) volume := (hF.1 0 h0).1.eNorm
  have hk := aemeasurable_convEnormSum_curve hm hF ht
  have hg : AEMeasurable (Function.uncurry fun s ξ =>
      ENNReal.ofReal (c * (t - s) ^ (-(1 / 2 : ℝ))) * convEnormSum (F s) ξ)
      ((volume.restrict (Ioo 0 t)).prod volume) := by
    refine AEMeasurable.mul ?_ hk
    refine Measurable.aemeasurable ?_
    refine ENNReal.measurable_ofReal.comp ?_
    exact measurable_const.mul ((measurable_const.sub measurable_fst).pow_const _)
  have h1 : hsNormSq m (F t) ≤ ∫⁻ ξ, ENNReal.ofReal (hsWeight m ξ) *
      (‖F 0 ξ‖ₑ + ∫⁻ s in Ioo 0 t,
        ENNReal.ofReal (c * (t - s) ^ (-(1 / 2 : ℝ))) * convEnormSum (F s) ξ) ^ 2 := by
    refine lintegral_mono fun ξ => ?_
    gcongr
    exact hpt ξ
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
  refine (lintegral_weighted_add_lintegral_sq_le hw ha hg).trans ?_
  refine add_le_add le_rfl ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  rw [lintegral_weighted_const_mul_sq _ _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ENNReal.ofReal (c * (t - s) ^ (-(1 / 2 : ℝ))) *
        (ENNReal.ofReal CY * freqL1Norm (F s) * hsNormSq m (F s) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact hY (F s) (hF.1 s hsT).1
    _ = _ := by
        rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_mul hc0]
        ring

end Breakdown.SmoothFlow
