/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Uniqueness.RegAprioriAuxMild
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.Lintegral
public import PDE.Analysis.Scalar.Powers

/-!
# The Duhamel formula bounds the Sobolev norm by an integral with the kernel `(t-s)^{-1/(2α)}`

## Motivation

The a priori bound of the Sobolev norm is a Gronwall argument. Its input is an integral
inequality for the norm, in which the `L¹` norm of the symbol appears as a weight. This
module derives the inequality from the Duhamel formula. It serves the continuation criterion
in the regularity of mild solutions on `ℝ³`, in the analogue with fractional dissipation
(question `unforced`).

## The idea

The nonlinear term at `ξ` is the projection of a sum of convolutions with one factor
`2πi ηⱼ`. Because the field is divergence free the derivative can be put on the outside, so
`|N(F)(ξ)| ≤ c |ξ| ∑ |Fⱼ * Fᵢ|(ξ)`. The heat factor absorbs `|ξ|`:
`|ξ| e^{-τ(2π|ξ|)^{2α}} ≤ c τ^{-1/(2α)}`. This gives the pointwise bound
`|F(t, ξ)| ≤ |F(0, ξ)| + ∫₀ᵗ c (t - s)^{-1/(2α)} convEnormSum (F s) ξ ds`. Taking the Sobolev
norm, with Minkowski's inequality in `s` and the bound of the weighted norm of a convolution
by the `L¹` norm of one factor times the Sobolev norm of the other, gives the inequality.

## Main results

* **all** `Breakdown.SmoothFlow.powerEnormMild`: for `α > 1`, `PowerEnormMildStatement α`: for
  `m ≥ 3` there is `c ≥ 0` such that for a solenoidal curve `F` in the Sobolev class of order
  `m` on `[0, T]` with the Duhamel formula, `t` in `[0, T]` and every `ξ`,
  `‖F t ξ‖ ≤ ‖F 0 ξ‖ + ∫ c (t - s)^{-1/(2α)} convEnormSum (F s) ξ ds`, the integral over `s`
  in `(0, t)`.
* **all** `Breakdown.SmoothFlow.powerHsMild_of`: for `α > 1`, `PowerEnormMildStatement α`
  implies `PowerHsMildStatement α`: under the same hypotheses, the square root of
  `hsNormSq m (F t)` is at most that of `hsNormSq m (F 0)` plus
  `C ∫ (t - s)^{-1/(2α)} freqL1Norm (F s) (hsNormSq m (F s))^{1/2} ds`.

The 14 private declarations are bounds of the heat symbol, the pointwise bound of the
advection symbol through the projection, and an inequality for weighted integrals.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpaceReg`; the module uses
`NavierStokes.Unforced.Uniqueness.RegAprioriAuxMild`. Both theorems are used in
`NavierStokes.Unforced.Frac.SpaceExports`; the second is a hypothesis of
`Breakdown.SmoothFlow.powerApriori_of`.

## What stays open

Nothing: the first statement has no hypothesis beyond `α > 1`, and the second follows from
it.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem pm_powerHeat_mul_le {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (ξ : Space) :
    powerHeatSymbol α τ ξ * (2 * π * ‖ξ‖) ≤ τ ^ (-(1 / (2 * α))) := by
  have hr : 0 ≤ 2 * π * ‖ξ‖ := by positivity
  have hα0 : 0 < 2 * α := by linarith
  have hp0 : 0 ≤ 1 / (2 * α) := by positivity
  have hp1 : 1 / (2 * α) ≤ 1 := by
    rw [div_le_one hα0]
    linarith
  have hs : 0 ≤ τ * (2 * π * ‖ξ‖) ^ (2 * α) := mul_nonneg hτ.le (Real.rpow_nonneg hr _)
  have key : (2 * π * ‖ξ‖) * τ ^ (1 / (2 * α)) =
      (τ * (2 * π * ‖ξ‖) ^ (2 * α)) ^ (1 / (2 * α)) := by
    rw [Real.mul_rpow hτ.le (Real.rpow_nonneg hr _), ← Real.rpow_mul hr,
      show 2 * α * (1 / (2 * α)) = 1 by field_simp, Real.rpow_one, mul_comm]
  have hτp : 0 < τ ^ (1 / (2 * α)) := Real.rpow_pos_of_pos hτ _
  rw [Real.rpow_neg hτ.le, ← one_div, le_div_iff₀ hτp]
  calc powerHeatSymbol α τ ξ * (2 * π * ‖ξ‖) * τ ^ (1 / (2 * α)) =
        Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α))) *
          (τ * (2 * π * ‖ξ‖) ^ (2 * α)) ^ (1 / (2 * α)) := by
        rw [mul_assoc, key]
        rfl
    _ ≤ Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α))) * Real.exp (τ * (2 * π * ‖ξ‖) ^ (2 * α)) := by
        gcongr
        exact rpow_le_exp_of_le_one hs hp0 hp1
    _ = 1 := by rw [← Real.exp_add]; simp

private theorem pm_enorm_mild_le {α : ℝ} {F : ℝ → Space → Coef} {T t : ℝ}
    (hD : IsPowerMildSymbol α F 0 T) (ht : t ∈ Icc 0 T) (ξ : Space) :
    ‖F t ξ‖ₑ ≤ ‖F 0 ξ‖ₑ + ∫⁻ s in Ioo 0 t,
      ENNReal.ofReal (powerHeatSymbol α (t - s) ξ) * ‖nonlinSymbol (F s) ξ‖ₑ := by
  rw [hD t ht ξ]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [eNorm_smul]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (pm_powerHeat_nonneg _ _ _)]
    exact ENNReal.ofReal_le_one.mpr (pmap_symbol_le_one α (by simpa using ht.1) ξ)
  · rw [intervalIntegral.integral_of_le ht.1]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine lintegral_mono fun s => ?_
    rw [eNorm_smul, ← ofReal_norm (((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ)), Complex.norm_real,
      Real.norm_of_nonneg (pm_powerHeat_nonneg _ _ _)]

theorem powerEnormMild (α : ℝ) (hα : 1 < α) : PowerEnormMildStatement α := by
  intro m hm
  obtain ⟨C1, hC1⟩ := weightedFreqL1_le 1
  obtain ⟨C0, hC0⟩ := weightedFreqL1_le 0
  refine ⟨1, zero_le_one, fun T F t hF hD hS ht ξ => ?_⟩
  refine (pm_enorm_mild_le hD ht ξ).trans (add_le_add le_rfl ?_)
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  obtain ⟨hmeas, hfin⟩ := hF.1 s hsT
  have hτ : 0 < t - s := sub_pos.mpr hs.2
  have hmono : ∀ k, k ≤ m → hsNormSq k (F s) < ⊤ := fun k hk =>
    lt_of_le_of_lt (hsNormSq_le_of_le hk _) hfin
  have hW : freqL1Norm (F s) < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C0))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hmono 2 (by omega)).ne))
    refine le_trans (lintegral_mono fun ξ => ?_) (hC0 (F s))
    simp
  have hG : gradFreqL1Norm (F s) < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C1))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hmono 3 (by omega)).ne))
    refine le_trans (lintegral_mono fun ξ => ?_) (hC1 (F s))
    gcongr
    simp
  rw [one_mul, nonlinSymbol, eNorm_neg]
  calc ENNReal.ofReal (powerHeatSymbol α (t - s) ξ) * ‖divFreeC ξ (advectionSymbol (F s) ξ)‖ₑ ≤
        ENNReal.ofReal (powerHeatSymbol α (t - s) ξ) * ‖advectionSymbol (F s) ξ‖ₑ := by
        gcongr
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (pm_norm_projC_le _ _)
    _ ≤ ENNReal.ofReal (powerHeatSymbol α (t - s) ξ) *
        (ENNReal.ofReal (2 * π * ‖ξ‖) * convEnormSum (F s) ξ) := by
        gcongr
        exact Breakdown.SmoothFlow.enorm_advectionSymbol_le (hS s hsT) hmeas hW hG (hmono 1 (by omega)) ξ
    _ = ENNReal.ofReal (powerHeatSymbol α (t - s) ξ * (2 * π * ‖ξ‖)) * convEnormSum (F s) ξ := by
        rw [ENNReal.ofReal_mul (pm_powerHeat_nonneg _ _ _), ← mul_assoc]
    _ ≤ _ := by
        gcongr
        exact pm_powerHeat_mul_le hα hτ ξ

theorem powerHsMild_of (α : ℝ) (_hα : 1 < α) (h1 : PowerEnormMildStatement α) :
    PowerHsMildStatement α := by
  intro m hm
  obtain ⟨c, hc0, hc⟩ := h1 m hm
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
      ENNReal.ofReal (c * (t - s) ^ (-(1 / (2 * α)))) * convEnormSum (F s) ξ)
      ((volume.restrict (Ioo 0 t)).prod volume) := by
    refine AEMeasurable.mul ?_ hk
    refine Measurable.aemeasurable ?_
    refine ENNReal.measurable_ofReal.comp ?_
    exact measurable_const.mul ((measurable_const.sub measurable_fst).pow_const _)
  have h1' : hsNormSq m (F t) ≤ ∫⁻ ξ, ENNReal.ofReal (hsWeight m ξ) *
      (‖F 0 ξ‖ₑ + ∫⁻ s in Ioo 0 t,
        ENNReal.ofReal (c * (t - s) ^ (-(1 / (2 * α)))) * convEnormSum (F s) ξ) ^ 2 := by
    refine lintegral_mono fun ξ => ?_
    gcongr
    exact hpt ξ
  refine (ENNReal.rpow_le_rpow h1' (by norm_num)).trans ?_
  refine (lintegral_weighted_add_lintegral_sq_le hw ha hg).trans ?_
  refine add_le_add le_rfl ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  rw [Breakdown.SmoothFlow.lintegral_weighted_const_mul_sq _ _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ENNReal.ofReal (c * (t - s) ^ (-(1 / (2 * α)))) *
        (ENNReal.ofReal CY * freqL1Norm (F s) * hsNormSq m (F s) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact hY (F s) (hF.1 s hsT).1
    _ = _ := by
        rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_mul hc0]
        ring

end Breakdown.SmoothFlow
