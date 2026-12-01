/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Frac.RHeat
public import NavierStokes.Unforced.FreqTr.FieldOp
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxDivFree
public import PDE.Analysis.Complex.Definitions

/-!
# The fractional heat flow and the projected test operator act as multipliers

## Motivation

The identification of a solution on the Fourier side with a mild solution in `Freq.X`
compares symbols. It needs the symbols of two operators of the realization: the heat flow
`fracHeatX α t` and the operator `fracHeatSolenoidal α τ`, which projects on `X` after
multiplying by `φ_τ(ξ) = 2π|ξ| e^{-τ(2π|ξ|)^{2α}}`. This module computes them. It serves the
identification step in the regularity of mild solutions on `ℝ³`, in the analogue with
fractional dissipation (question `unforced`).

## The idea

The heat flow on `X` is the restriction of an operator on `L²` that multiplies by the heat
factor almost everywhere. For the second operator, let `A` be a symbol in `L¹ ∩ L²` with
`A(-ξ) = conj A(ξ)`. Its field `physField A` is a real field in `L²` with Fourier transform
`A`. The multiplier `φ_τ` is continuous, even and bounded by `1 + τ⁻¹`. The projection on `X`
of a conjugate symmetric symbol removes the component along `ξ`, which is the map
`divFreeC ξ`. So the symbol of the result is `φ_τ(ξ) divFreeC ξ (A ξ)`.

## Main results

* **all** `Breakdown.SmoothFlow.powerHeatX`: `PowerHeatXStatement α` for every `α`: the symbol
  of `fracHeatX α t x` is `fracHeatFactor α t ξ` times the symbol of `x`, almost everywhere.
* **all** `Breakdown.SmoothFlow.powerSolenoidal`: for `α > 1`, `PowerSolenoidalStatement α`:
  `fracPhiFactor α τ` is continuous and even, `‖fracPhiFactor α τ ξ‖ ≤ C (1 + τ⁻¹)` for
  `τ > 0`, and for `A` in `L¹ ∩ L²` with `A (-ξ) = conjVec (A ξ)` and `τ > 0` the symbol of
  `fracHeatSolenoidal α τ` applied to the `L²` class of `physField A` is
  `fracPhiFactor α τ ξ • divFreeC ξ (A ξ)` almost everywhere.

The other 4 public declarations say that the multiplier is nonnegative, continuous, even and
bounded in norm. The private declaration computes the projection of the transform of a
physical field.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpaceReg`. The module uses
`NavierStokes.Unforced.Frac.RHeat`, `NavierStokes.Unforced.FreqTr.FieldOp` and
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxDivFree`. Both end theorems are used in
`NavierStokes.Unforced.Frac.SpaceExports` and in the folder `FracCert`
(`NavierStokes.Unforced.FracCert.SmoothMomentStepAux`,
`NavierStokes.Unforced.FracCert.SmoothMomentStepSymbol`).

The module uses the shared lemma `Breakdown.Freq.factor_le` of
`NavierStokes.Unforced.Frac.StRealize`.

## What stays open

Nothing: the two statements are proved without further hypotheses.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

namespace PowerInternal.HeatProj

theorem powerPhi_norm_le {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (ξ : Space) :
    ‖fracPhiFactor α τ ξ‖ ≤ 1 + τ⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Freq.fracPhiFactor_nonneg α τ ξ)]
  exact Freq.factor_le hα hτ ξ

end PowerInternal.HeatProj

open PowerInternal.HeatProj

theorem powerHeatX (α : ℝ) : PowerHeatXStatement α := by
  intro t x
  have hm : Measurable fun ξ : Space => fracHeatFactor α t ξ :=
    Breakdown.FracInternal.RHeat.measurable_factor α t
  have hreal := fieldOpRealized (ContinuousLinearEquiv.refl ℝ Space)
    (fun ξ => fracHeatFactor α t ξ • ContinuousLinearMap.id ℝ Coef) 1
    (hm.aestronglyMeasurable.smul aestronglyMeasurable_const) (fun ξ => by
      refine (norm_smul_le _ _).trans ?_
      have h1 : ‖fracHeatFactor α t ξ‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (Freq.factor_pos α t ξ)]
        exact Freq.factor_le_one α t ξ
      calc ‖fracHeatFactor α t ξ‖ * ‖ContinuousLinearMap.id ℝ Coef‖ ≤ 1 * 1 :=
            mul_le_mul h1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have e := (fracHeatSemigroup α).2.2.2.2.2 t x
  have h2 := hreal (x : L2C)
  rw [e]
  filter_upwards [h2] with ξ hξ
  rw [Complex.coe_smul]
  exact hξ

open Internal.RegIdentifyDivFree Internal.RegEmbed in
private theorem coe_powerProj_physField {α : ℝ} (hα : 1 < α) {A : Space → Coef}
    (h1 : MemLp A 1 volume) (h2 : MemLp A 2 volume) (hA : ∀ ξ, A (-ξ) = conjVec (A ξ))
    {τ : ℝ} (hτ : 0 < τ) :
    ((fracHeatSolenoidal α τ (toLpOrZero 2 (physField A)) : X) : Space → Coef) =ᵐ[volume]
      fun ξ => ((fracPhiFactor α τ ξ : ℝ) : ℂ) • divFreeC ξ (A ξ) := by
  set k : L2C := fieldOp id (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef)
    (toLpOrZero 2 A) with hk_def
  have hk : (k : Space → Coef) =ᵐ[volume] fun ξ => fracPhiFactor α τ ξ • A ξ := by
    have : (k : Space → Coef) =ᵐ[volume]
        fun ξ => (fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef)
          ((toLpOrZero 2 A : Space → Coef) ξ) :=
      fieldOpRealized (ContinuousLinearEquiv.refl ℝ Space)
      (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef) (1 + τ⁻¹)
      ((Freq.continuous_factor hα τ).aestronglyMeasurable.smul aestronglyMeasurable_const)
      (fun ξ => (norm_smul_le _ _).trans (by
        calc ‖fracPhiFactor α τ ξ‖ * ‖ContinuousLinearMap.id ℝ Coef‖ ≤
              ‖fracPhiFactor α τ ξ‖ * 1 :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (norm_nonneg _)
          _ ≤ _ := by rw [mul_one]; exact powerPhi_norm_le hα hτ ξ))
      (toLpOrZero 2 A)
    filter_upwards [this, Freq.toLpOrZero_ae_eq h2] with ξ a b
    rw [a]
    simp [b]
  set c : L2C := fieldOp id (fun ξ => ContinuousLinearMap.id ℝ Coef - longitudinal ξ) k
    with hc_def
  have hc0 : (c : Space → Coef) =ᵐ[volume] fun ξ => k ξ - longitudinal ξ (k ξ) := by
    have : (c : Space → Coef) =ᵐ[volume]
        fun ξ => (ContinuousLinearMap.id ℝ Coef - longitudinal ξ) ((k : Space → Coef) ξ) :=
      fieldOpRealized (ContinuousLinearEquiv.refl ℝ Space)
      (fun ξ => ContinuousLinearMap.id ℝ Coef - longitudinal ξ) 2
      (aestronglyMeasurable_const.sub Freq.aesm_longitudinal)
      (fun ξ => (norm_sub_le _ _).trans (by
        linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Coef),
          Freq.norm_longitudinal_le ξ]))
      k
    filter_upwards [this] with ξ a
    rw [a]
    rfl
  have hc : (c : Space → Coef) =ᵐ[volume]
      fun ξ => ((fracPhiFactor α τ ξ : ℝ) : ℂ) • divFreeC ξ (A ξ) := by
    filter_upwards [hc0, hk] with ξ a b
    rw [a, b, map_smul, ← smul_sub, ← divFreeC_eq_sub, Complex.coe_smul]
  have hcS : c ∈ Sig := by
    simp only [Sig, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      _root_.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    constructor
    · apply Lp.ext
      have hneg : (fun ξ => (c : Space → Coef) (-ξ)) =ᵐ[volume]
          fun ξ => ((fracPhiFactor α τ (-ξ) : ℝ) : ℂ) • divFreeC (-ξ) (A (-ξ)) :=
        (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae_eq_comp hc
      filter_upwards [fieldOpRealized (ContinuousLinearEquiv.neg ℝ) (fun _ => conjVec) ‖conjVec‖
        aestronglyMeasurable_const (fun _ => le_rfl) c, hneg, hc] with ξ a b d
      change (reflConj c : Space → Coef) ξ = _ at a
      rw [a]
      change conjVec ((c : Space → Coef) (-ξ)) = _
      rw [b, d, Freq.fracPhi_neg, hA, conjVec_smul, conjVec_divFreeC_neg]
      simp [Complex.conj_ofReal]
    · apply Lp.ext
      have hl : (fieldOp id longitudinal c : Space → Coef) =ᵐ[volume]
          fun ξ => longitudinal ξ ((c : Space → Coef) ξ) :=
        fieldOpRealized (ContinuousLinearEquiv.refl ℝ Space) longitudinal 1
          Freq.aesm_longitudinal Freq.norm_longitudinal_le c
      filter_upwards [hl, hc, Lp.coeFn_zero Coef 2 volume] with ξ a b d
      rw [a, d, b, Complex.coe_smul, map_smul, longitudinal_divFreeC, smul_zero]
      rfl
  have horth : ∀ w ∈ Sig, inner ℝ (k - c) w = 0 := by
    intro w hw
    have hw2 : fieldOp id longitudinal w = 0 := by
      simp only [Sig, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
      exact hw.2
    have hwl : ∀ᵐ ξ ∂(volume : Measure Space), longitudinal ξ ((w : Space → Coef) ξ) = 0 := by
      have hl : (fieldOp id longitudinal w : Space → Coef) =ᵐ[volume]
          fun ξ => longitudinal ξ ((w : Space → Coef) ξ) :=
        fieldOpRealized (ContinuousLinearEquiv.refl ℝ Space) longitudinal 1
          Freq.aesm_longitudinal Freq.norm_longitudinal_le w
      filter_upwards [hl, Lp.coeFn_zero Coef 2 volume] with ξ a d
      rw [← a, hw2, d]
      rfl
    rw [MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_sub k c, hc0, hwl] with ξ a b d
    rw [a, Pi.sub_apply, b, sub_sub_cancel]
    exact inner_longitudinal_eq_zero d _
  have hproj : fracHeatSolenoidal α τ (toLpOrZero 2 (physField A)) = ⟨c, hcS⟩ := by
    have e : fracHeatSolenoidal α τ (toLpOrZero 2 (physField A)) = projX k := by
      simp only [fracHeatSolenoidal, ContinuousLinearMap.comp_apply,
        freqTrR_complexify_physField h1 h2 hA, hk_def]
    rw [e]
    apply Subtype.ext
    have := Submodule.eq_starProjection_of_mem_of_inner_eq_zero hcS horth
    rw [Submodule.starProjection_apply] at this
    exact this
  rw [hproj]
  exact hc

theorem powerSolenoidal (α : ℝ) (hα : 1 < α) : PowerSolenoidalStatement α :=
  ⟨Freq.continuous_factor hα, Freq.fracPhi_neg α, ⟨1, fun τ hτ ξ => by
    rw [one_mul]; exact powerPhi_norm_le hα hτ ξ⟩,
    fun _ h1 h2 hA _ hτ => coe_powerProj_physField hα h1 h2 hA hτ⟩

end Breakdown.SmoothFlow
