/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxSymm
public import NavierStokes.Unforced.Uniqueness.RegUniqueAux2
public import NavierStokes.Unforced.Uniqueness.RegPersistAux
public import PDE.Analysis.Complex.Coef
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# The Duhamel integral gains one derivative and is continuous in time

The integral `∫ₐᵗ e^{-4π²(t-s)|ξ|²} N(s, ξ) ds` of a family `N(s)` of symbols against the heat
factor is one derivative smoother than `N` and continuous in `t`.
`Breakdown.SmoothFlow.varConstIntegral_isHsCurve` says: if `(ξ, s) ↦ N(s, ξ)` is measurable up to a
null set and `‖N(s)‖²_{Hⁿ} ≤ K` on `[a, b]`, then `varConstIntegral a N` is a continuous curve in
`H^{n+1}` on `[a, b]`. `Breakdown.SmoothFlow.varConstMap_isHsCurve` in
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurve` applies it to the nonlinear term.

## Motivation

The Picard map contains the integral of the nonlinear term against the heat factor. The nonlinear
term loses one derivative. This module proves that the integral gains it back and gives a
continuous curve. It serves the local existence of the regularity step of the chain from a profile
to the breakdown on `ℝ³` (question `unforced`).

## The idea

By the Cauchy–Schwarz inequality in time,
`|∫ₐᵗ e^{-4π²(t-s)|ξ|²} N(s, ξ) ds|² ≤ ∫ₐᵗ e^{-8π²(t-s)|ξ|²} ds · ∫ₐᵗ |N(s, ξ)|² ds`, and
`(1 + |ξ|²) ∫ₐᵗ e^{-8π²(t-s)|ξ|²} ds ≤ (t - a) + 1`. So one factor `1 + |ξ|²` of the weight is
paid by the heat factor, and the `H^{n+1}` norm of the integral is bounded by the integral in
time of the `Hⁿ` norms of `N(s)`. This bound does not depend on `t`, and it is the dominating
function in the proof of continuity in time by dominated convergence.

## Main results

* **definition** `Breakdown.SmoothFlow.varConstIntegral`: the symbol
  `∫ₐᵗ e^{-4π²(t-s)|ξ|²} N(s, ξ) ds` of a family `N(s)` of symbols.
* **general lemma** `Breakdown.SmoothFlow.varConstIntegral_isHsCurve`: if `(ξ, s) ↦ N(s, ξ)` is
  measurable up to a null set on `ℝ³ × [a, b]` and `‖N(s)‖²_{Hⁿ} ≤ K` for `s` in `[a, b]`, then
  the curve `t ↦ ∫ₐᵗ e^{-4π²(t-s)|ξ|²} N(s) ds` is continuous in `H^{n+1}` on `[a, b]`.

## Relations

Uses `NavierStokes.Unforced.Uniqueness.RegLocalAuxSymm`,
`NavierStokes.Unforced.Uniqueness.RegUniqueAux2` and
`NavierStokes.Unforced.Uniqueness.RegPersistAux`. Used by
`Breakdown.SmoothFlow.varConstMap_isHsCurve` in
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurve`.

The proofs use `ENNReal.rpow_two` of Mathlib.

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

/-- The symbol `∫ₐᵗ e^(-4π²(t-s)|ξ|²) N(s, ξ) ds` of a family `N(s)` of symbols. -/
def varConstIntegral (a : ℝ) (N : ℝ → Space → Coef) (t : ℝ) (ξ : Space) : Coef :=
  ∫ s in a..t, ((heatSymbol (t - s) ξ : ℝ) : ℂ) • N s ξ

private theorem heat_mul (t s : ℝ) (ξ : Space) :
    heatSymbol (t - s) ξ = heatSymbol t ξ * heatSymbol (-s) ξ := by
  unfold heatSymbol
  rw [← Real.exp_add]
  congr 1
  ring

private theorem heat_sq (τ : ℝ) (ξ : Space) :
    heatSymbol τ ξ ^ 2 = Real.exp (-(8 * π ^ 2 * ‖ξ‖ ^ 2) * τ) := by
  unfold heatSymbol
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private theorem enorm_ofReal_heat (τ : ℝ) (ξ : Space) :
    ‖(((heatSymbol τ ξ : ℝ) : ℂ))‖ₑ = ENNReal.ofReal (heatSymbol τ ξ) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (heatSymbol_nonneg' _ _)]

private theorem lintegral_heat_sq_le {a t : ℝ} (hat : a ≤ t) (ξ : Space) :
    ENNReal.ofReal (1 + ‖ξ‖ ^ 2) * ∫⁻ s in Ioc a t, ‖(((heatSymbol (t - s) ξ : ℝ) : ℂ))‖ₑ ^ 2 ≤
      ENNReal.ofReal ((t - a) + 1) := by
  have hpt : ∀ s, ‖(((heatSymbol (t - s) ξ : ℝ) : ℂ))‖ₑ ^ 2 =
      ENNReal.ofReal (Real.exp (-(8 * π ^ 2 * ‖ξ‖ ^ 2) * (t - s))) := by
    intro s
    rw [enorm_ofReal_heat, ← ENNReal.ofReal_pow (heatSymbol_nonneg' _ _), heat_sq]
  simp only [hpt]
  have hc : Continuous (fun s : ℝ => Real.exp (-(8 * π ^ 2 * ‖ξ‖ ^ 2) * (t - s))) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall fun s => (Real.exp_pos _).le), ← intervalIntegral.integral_of_le hat,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (one_add_mul_integral_exp_neg_le hat (by positivity))

private theorem enorm_varConstIntegral_sq_le {a t : ℝ} (hat : a ≤ t) (N : ℝ → Space → Coef)
    (ξ : Space) (hm : AEMeasurable (fun s => ‖N s ξ‖ₑ) (volume.restrict (Ioc a t))) :
    ‖varConstIntegral a N t ξ‖ₑ ^ 2 ≤
      (∫⁻ s in Ioc a t, ‖(((heatSymbol (t - s) ξ : ℝ) : ℂ))‖ₑ ^ 2) * ∫⁻ s in Ioc a t, ‖N s ξ‖ₑ ^ 2 := by
  have h1 : ‖varConstIntegral a N t ξ‖ₑ ≤
      ∫⁻ s in Ioc a t, ‖(((heatSymbol (t - s) ξ : ℝ) : ℂ))‖ₑ * ‖N s ξ‖ₑ := by
    unfold varConstIntegral
    rw [intervalIntegral.integral_of_le hat]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    congr 1
    funext s
    rw [eNorm_smul]
  have hh : AEMeasurable (fun s => ‖(((heatSymbol (t - s) ξ : ℝ) : ℂ))‖ₑ) (volume.restrict (Ioc a t)) := by
    have : Continuous (fun s => (((heatSymbol (t - s) ξ : ℝ) : ℂ))) := by
      unfold heatSymbol
      fun_prop
    exact this.measurable.eNorm.aemeasurable
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc a t)) Real.HolderConjugate.two_two hh hm
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h2
  calc ‖varConstIntegral a N t ξ‖ₑ ^ 2
      ≤ (∫⁻ s in Ioc a t, ‖(((heatSymbol (t - s) ξ : ℝ) : ℂ))‖ₑ * ‖N s ξ‖ₑ) ^ 2 :=
        pow_le_pow_left₀ bot_le h1 2
    _ ≤ ((∫⁻ s in Ioc a t, ‖(((heatSymbol (t - s) ξ : ℝ) : ℂ))‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ s in Ioc a t, ‖N s ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ bot_le h2 2
    _ = _ := by
      have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [mul_pow, hsq, hsq]

private theorem varConst_weight_le {a b t : ℝ} (ht : t ∈ Icc a b) (n : ℕ) (N : ℝ → Space → Coef)
    (ξ : Space) (hm : AEMeasurable (fun s => ‖N s ξ‖ₑ) (volume.restrict (Icc a b))) :
    ENNReal.ofReal (hsWeight (n + 1) ξ) * ‖varConstIntegral a N t ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal ((b - a) + 1) * (ENNReal.ofReal (hsWeight n ξ) * ∫⁻ s in Icc a b, ‖N s ξ‖ₑ ^ 2) := by
  have hsub : Ioc a t ⊆ Icc a b := fun x hx => ⟨hx.1.le, hx.2.trans ht.2⟩
  have h2 := enorm_varConstIntegral_sq_le ht.1 N ξ (hm.mono_set hsub)
  have h3 := lintegral_heat_sq_le ht.1 ξ
  have h4 : ENNReal.ofReal ((t - a) + 1) ≤ ENNReal.ofReal ((b - a) + 1) :=
    ENNReal.ofReal_le_ofReal (by linarith [ht.2])
  have h5 : ∫⁻ s in Ioc a t, ‖N s ξ‖ₑ ^ 2 ≤ ∫⁻ s in Icc a b, ‖N s ξ‖ₑ ^ 2 := lintegral_mono_set hsub
  rw [hsWeight_succ, mul_assoc]
  calc ENNReal.ofReal (hsWeight n ξ) * (ENNReal.ofReal (1 + ‖ξ‖ ^ 2) * ‖varConstIntegral a N t ξ‖ₑ ^ 2)
      ≤ ENNReal.ofReal (hsWeight n ξ) * (ENNReal.ofReal (1 + ‖ξ‖ ^ 2) *
          ((∫⁻ s in Ioc a t, ‖(((heatSymbol (t - s) ξ : ℝ) : ℂ))‖ₑ ^ 2) * ∫⁻ s in Ioc a t, ‖N s ξ‖ₑ ^ 2)) := by
        gcongr
    _ = ENNReal.ofReal (hsWeight n ξ) * ((ENNReal.ofReal (1 + ‖ξ‖ ^ 2) *
          ∫⁻ s in Ioc a t, ‖(((heatSymbol (t - s) ξ : ℝ) : ℂ))‖ₑ ^ 2) * ∫⁻ s in Ioc a t, ‖N s ξ‖ₑ ^ 2) := by
        rw [mul_assoc]
    _ ≤ ENNReal.ofReal (hsWeight n ξ) * (ENNReal.ofReal ((b - a) + 1) * ∫⁻ s in Icc a b, ‖N s ξ‖ₑ ^ 2) := by
        gcongr
        exact h3.trans h4
    _ = _ := by rw [mul_left_comm]

/-- The Duhamel integral of a family that is bounded in `Hⁿ` is a continuous curve in `H^{n+1}`. If
`(ξ, s) ↦ N(s, ξ)` is measurable up to a null set and `‖N(s)‖²_{Hⁿ} ≤ K` for `s` in `[a, b]`, then
`IsHsCurve (n + 1) (varConstIntegral a N) a b`. The proof uses the Cauchy–Schwarz inequality in time
and `(1 + |ξ|²) ∫ₐᵗ e^{-8π²(t-s)|ξ|²} ds ≤ (t - a) + 1` to bound the weighted square of the integral
by `((b - a) + 1) (1 + |ξ|²)ⁿ ∫ₐᵇ |N(s, ξ)|² ds`, which is integrable in `ξ` and does not depend on
`t`, and gets continuity in `t` by dominated convergence. -/
theorem varConstIntegral_isHsCurve (n : ℕ) {a b : ℝ} (N : ℝ → Space → Coef) (K : ℝ)
    (hN : AEStronglyMeasurable (fun p : Space × ℝ => N p.2 p.1)
      ((volume : Measure Space).prod (volume.restrict (Icc a b))))
    (hK : ∀ s ∈ Icc a b, hsNormSq n (N s) ≤ ENNReal.ofReal K) :
    IsHsCurve (n + 1) (varConstIntegral a N) a b := by
  -- Here `J ξ` is the integral of `‖N s ξ‖ₑ ^ 2` over `s` in `Icc a b`. It is measurable in `ξ` up
  -- to a null set (`hJm`).
  set J : Space → ℝ≥0∞ := fun ξ => ∫⁻ s in Icc a b, ‖N s ξ‖ₑ ^ 2 with hJ
  have hmξ : ∀ᵐ ξ ∂(volume : Measure Space),
      AEStronglyMeasurable (fun s => N s ξ) (volume.restrict (Icc a b)) := hN.prodMk_left
  have hJm : AEMeasurable J volume := (hN.eNorm.pow_const 2).lintegral_prod_right'
  have hwJm : AEMeasurable (fun ξ => ENNReal.ofReal (hsWeight n ξ) * J ξ) volume :=
    (pmap_measurable_weight n).aemeasurable.mul hJm
  -- The weighted integral of `J` is finite (`hfin`): by Tonelli it is a time integral with
  -- integrand at most `ENNReal.ofReal K`, by the hypothesis `hK`.
  have hfin : ∫⁻ ξ, ENNReal.ofReal (hsWeight n ξ) * J ξ ≠ ⊤ := by
    have e1 : ∫⁻ ξ, ENNReal.ofReal (hsWeight n ξ) * J ξ =
        ∫⁻ ξ, ∫⁻ s in Icc a b, ENNReal.ofReal (hsWeight n ξ) * ‖N s ξ‖ₑ ^ 2 := by
      refine lintegral_congr fun ξ => ?_
      rw [hJ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hprod : AEMeasurable (Function.uncurry fun (ξ : Space) (s : ℝ) =>
        ENNReal.ofReal (hsWeight n ξ) * ‖N s ξ‖ₑ ^ 2)
        ((volume : Measure Space).prod (volume.restrict (Icc a b))) :=
      ((pmap_measurable_weight n).comp measurable_fst).aemeasurable.mul (hN.eNorm.pow_const 2)
    rw [e1, lintegral_lintegral_swap hprod]
    have e2 : ∫⁻ s in Icc a b, ∫⁻ ξ, ENNReal.ofReal (hsWeight n ξ) * ‖N s ξ‖ₑ ^ 2 ≤
        ∫⁻ s in Icc a b, ENNReal.ofReal K :=
      lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hK))
    refine ne_top_of_le_ne_top ?_ e2
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- For almost every `ξ`: `hsWeight (n + 1) ξ` times `‖varConstIntegral a N t ξ‖ₑ ^ 2` is at most
  -- `(b - a) + 1` times `hsWeight n ξ` times `J ξ`.
  have hbound : ∀ t ∈ Icc a b, ∀ᵐ ξ ∂(volume : Measure Space),
      ENNReal.ofReal (hsWeight (n + 1) ξ) * ‖varConstIntegral a N t ξ‖ₑ ^ 2 ≤
        ENNReal.ofReal ((b - a) + 1) * (ENNReal.ofReal (hsWeight n ξ) * J ξ) := by
    intro t ht
    filter_upwards [hmξ] with ξ hξ
    exact varConst_weight_le ht n N ξ hξ.eNorm
  -- For `t` in `Icc a b` the function `varConstIntegral a N t` is measurable up to a null set
  -- (`hmeas`), by measurability on the product with `Ioc a t`.
  have hmeas : ∀ t ∈ Icc a b, AEStronglyMeasurable (varConstIntegral a N t) volume := by
    intro t ht
    have hsub : Ioc a t ⊆ Icc a b := fun x hx => ⟨hx.1.le, hx.2.trans ht.2⟩
    have e : (volume : Measure Space).prod (volume.restrict (Ioc a t)) =
        ((volume : Measure Space).prod (volume.restrict (Icc a b))).restrict (univ ×ˢ Ioc a t) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.2 hsub]
    have hN' : AEStronglyMeasurable (fun p : Space × ℝ => N p.2 p.1)
        ((volume : Measure Space).prod (volume.restrict (Ioc a t))) := by
      rw [e]
      exact hN.restrict
    have hc : Continuous (fun p : Space × ℝ => ((heatSymbol (t - p.2) p.1 : ℝ) : ℂ)) := by
      unfold heatSymbol
      fun_prop
    have h := (hc.aestronglyMeasurable.smul hN').integral_prod_right'
    have e2 : varConstIntegral a N t = fun ξ => ∫ s in Ioc a t,
        ((heatSymbol (t - s) ξ : ℝ) : ℂ) • N s ξ := by
      funext ξ
      unfold varConstIntegral
      rw [intervalIntegral.integral_of_le ht.1]
    rw [e2]
    exact h
  -- The two parts of `IsHsCurve`. First, at each time: measurability is `hmeas`, and the norm is
  -- finite by `hbound` and `hfin`.
  refine ⟨fun t ht => ⟨hmeas t ht, ?_⟩, fun t₀ ht₀ => ?_⟩
  · unfold hsNormSq
    refine lt_of_le_of_lt (lintegral_mono_ae (hbound t ht)) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hfin)
  -- Second part, continuity at `t₀`. For almost every `ξ` the weighted squared difference tends to
  -- zero as `t` tends to `t₀` in `Icc a b` (`hlim`).
  · have hab : a ≤ b := ht₀.1.trans ht₀.2
    have hlim : ∀ᵐ ξ ∂(volume : Measure Space), Tendsto (fun t => ENNReal.ofReal (hsWeight (n + 1) ξ) *
        ‖(varConstIntegral a N t - varConstIntegral a N t₀) ξ‖ₑ ^ 2) (𝓝[Icc a b] t₀) (𝓝 0) := by
      filter_upwards [hmξ, ae_lt_top' hwJm hfin] with ξ hξ hfξ
      have hJξ : J ξ < ⊤ := by
        refine lt_of_le_of_lt ?_ hfξ
        calc J ξ = 1 * J ξ := (one_mul _).symm
          _ ≤ ENNReal.ofReal (hsWeight n ξ) * J ξ := by gcongr; exact one_le_hsWeight' n ξ
      have hL2 : MemLp (fun s => N s ξ) 2 (volume.restrict (Icc a b)) := by
        refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
        rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hξ]
        simpa [ENNReal.rpow_two] using hJξ
      have hint : IntegrableOn (fun s => N s ξ) (Icc a b) := hL2.integrable one_le_two
      have hcs : Continuous (fun s : ℝ => ((heatSymbol (-s) ξ : ℝ) : ℂ)) := by
        unfold heatSymbol
        fun_prop
      have hint2 : IntegrableOn (fun s => ((heatSymbol (-s) ξ : ℝ) : ℂ) • N s ξ) (uIcc a b) := by
        rw [uIcc_of_le hab]
        exact hint.continuousOn_smul hcs.continuousOn isCompact_Icc
      have hP := intervalIntegral.continuousOn_primitive_interval hint2
      rw [uIcc_of_le hab] at hP
      have hct : Continuous (fun t : ℝ => ((heatSymbol t ξ : ℝ) : ℂ)) := by
        unfold heatSymbol
        fun_prop
      -- The heat factor splits: `varConstIntegral a N t ξ` is `heatSymbol t ξ` times a primitive of
      -- `heatSymbol (-s) ξ` times `N s ξ`, so continuous in `t`.
      have hfac : ∀ t, varConstIntegral a N t ξ = ((heatSymbol t ξ : ℝ) : ℂ) •
          ∫ s in a..t, ((heatSymbol (-s) ξ : ℝ) : ℂ) • N s ξ := by
        intro t
        unfold varConstIntegral
        rw [← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [heat_mul, Complex.ofReal_mul, mul_smul]
      have hcw : ContinuousWithinAt (fun t => varConstIntegral a N t ξ) (Icc a b) t₀ := by
        simp only [hfac]
        exact hct.continuousWithinAt.smul (hP t₀ ht₀)
      have h0 : Tendsto (fun t => varConstIntegral a N t ξ - varConstIntegral a N t₀ ξ)
          (𝓝[Icc a b] t₀) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 hcw
      have h1 : Tendsto (fun t => ‖varConstIntegral a N t ξ - varConstIntegral a N t₀ ξ‖ₑ)
          (𝓝[Icc a b] t₀) (𝓝 0) := by
        have h := (continuous_eNorm.tendsto (0 : Coef)).comp h0
        rw [eNorm_zero] at h
        exact h
      have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (hsWeight (n + 1) ξ))
        (ENNReal.Tendsto.pow (n := 2) h1) (Or.inr ENNReal.ofReal_ne_top)
      simpa using h2
    -- Dominated convergence finishes. The majorant is four times the bound of `hbound`, used at `t`
    -- and at `t₀`, and its integral is finite by `hfin`.
    have hmain := tendsto_lintegral_filter_of_dominated_convergence'
      (fun ξ => 4 * (ENNReal.ofReal ((b - a) + 1) * (ENNReal.ofReal (hsWeight n ξ) * J ξ)))
      (F := fun t ξ => ENNReal.ofReal (hsWeight (n + 1) ξ) *
        ‖(varConstIntegral a N t - varConstIntegral a N t₀) ξ‖ₑ ^ 2) (f := fun _ => 0) ?_ ?_ ?_ hlim
    · simpa [hsNormSq] using hmain
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (pmap_measurable_weight (n + 1)).aemeasurable.mul
        (((hmeas t ht).sub (hmeas t₀ ht₀)).eNorm.pow_const 2)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hbound t ht, hbound t₀ ht₀] with ξ h1 h2
      calc ENNReal.ofReal (hsWeight (n + 1) ξ) * ‖(varConstIntegral a N t - varConstIntegral a N t₀) ξ‖ₑ ^ 2
          ≤ ENNReal.ofReal (hsWeight (n + 1) ξ) * (2 * ‖varConstIntegral a N t ξ‖ₑ ^ 2 +
              2 * ‖varConstIntegral a N t₀ ξ‖ₑ ^ 2) := by
            gcongr
            exact enorm_sub_sq_le_coef _ _
        _ = 2 * (ENNReal.ofReal (hsWeight (n + 1) ξ) * ‖varConstIntegral a N t ξ‖ₑ ^ 2) +
              2 * (ENNReal.ofReal (hsWeight (n + 1) ξ) * ‖varConstIntegral a N t₀ ξ‖ₑ ^ 2) := by
            rw [mul_add, mul_left_comm, mul_left_comm (ENNReal.ofReal _) 2]
        _ ≤ 2 * (ENNReal.ofReal ((b - a) + 1) * (ENNReal.ofReal (hsWeight n ξ) * J ξ)) +
              2 * (ENNReal.ofReal ((b - a) + 1) * (ENNReal.ofReal (hsWeight n ξ) * J ξ)) := by
            gcongr
        _ = _ := by
            rw [← add_mul]
            norm_num
    · rw [lintegral_const_mul' 4 _ (by norm_num), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)

end Breakdown.SmoothFlow
