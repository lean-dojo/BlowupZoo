/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Uniqueness.RegPersistAux
public import NavierStokes.Unforced.Uniqueness.RegPersistAuxNonlin
public import NavierStokes.Unforced.Uniqueness.RegPersistAuxProductBound
public import NavierStokes.Unforced.Uniqueness.RegPersistAuxMeas
public import NavierStokes.Unforced.Uniqueness.RegPersistAuxHeat
import PDE.Spaces.Sobolev.Inequalities.Ladyzhenskaya.LineProduct
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# The Duhamel integral gains half a derivative

Along a solution on the Fourier side that is bounded in `H^r`, the Duhamel integral of the nonlinear
term is bounded in `H^{r+1/2}`. `Breakdown.SmoothFlow.fracNormSq_varConst_gain` says: if `F` is
continuous in `H³` on `[a, b]`, satisfies the Duhamel formula, is solenoidal and has
`‖F(s)‖²_{H^r} ≤ B`, then `‖F(t) - e^{-4π²(t-a)|ξ|²} F(a)‖²_{H^{r+1/2}} ≤ B'` there for some `B'`.
`Breakdown.SmoothFlow.isHsCurve_of_persist` iterates this step.

## Motivation

How much more regular than the solution is the Duhamel integral of its nonlinear term? This module
proves a gain of half a derivative, the step that the persistence of regularity iterates. It
serves the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

For a solenoidal symbol, `|N(f)(ξ)| ≤ C |ξ| (|f| ∗ |f|)(ξ)`, and the weighted norm of the
convolution is bounded: `∫ (1 + |ξ|²)^r (|f| ∗ |f|)² dξ ≤ C ‖f‖²_{H^r} ‖f‖²_{L¹}`. The square of
the heat factor absorbs the factor `|ξ|² (1 + |ξ|²)^{1/2}` at the cost of `C τ^{-3/2}`. The
Cauchy–Schwarz inequality in time, with the weight `(t - s)^{-3/4}`, which is integrable, then
bounds the `H^{r+1/2}` norm of the Duhamel integral by the supremum of the `H^r` norms and of
the `L¹` norms of the solution. The `L¹` norms are bounded because the curve is continuous in
`H³`.

## Main results

* **all** `Breakdown.SmoothFlow.fracNormSq_varConst_gain`: let `F` be continuous in `H³` on
  `[a, b]`, satisfy the Duhamel formula and be solenoidal at each time, and let `r ≥ 0`. If
  `‖F(s)‖²_{H^r} ≤ B` for `s` in `[a, b]`, then there is `B'` with
  `‖F(t) - e^{-4π²(t-a)|ξ|²} F(a)‖²_{H^{r+1/2}} ≤ B'` for `t` in `[a, b]`.

## Relations

Uses `Breakdown.SmoothFlow.enorm_nonlinSymbol_le`,
`Breakdown.SmoothFlow.lintegral_weight_conv_sq_le`, `Breakdown.SmoothFlow.heatSymbol_gain_le` and
`Breakdown.SmoothFlow.aemeasurable_enorm_nonlinSymbol` of the modules `RegPersistAuxNonlin`,
`RegPersistAuxProductBound`, `RegPersistAuxHeat` and `RegPersistAuxMeas`. Used by
`Breakdown.SmoothFlow.isHsCurve_of_persist` in `NavierStokes.Unforced.Uniqueness.RegPersist`.

The proofs use `SobolevSpace.Inequalities.lintegral_mul_sq_le` of PDEAtlas
(`PDE.Spaces.Sobolev.Inequalities.Ladyzhenskaya.LineProduct`), which is imported for the proofs
only, so that no other module sees it.

## What stays open

Nothing beyond the hypotheses on the curve. The statement gives the existence of `B'`, not its
value.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- A bound of the solution in `H^r` gives a bound of its Duhamel integral in `H^{r+1/2}`. If `F` is
continuous in `H³` on `[a, b]`, satisfies the Duhamel formula, is solenoidal at each time, and
`‖F(s)‖²_{H^r} ≤ B` on `[a, b]` with `r ≥ 0`, then there is `B'` with
`‖F(t) - heatPart a (F a) t‖²_{H^{r+1/2}} ≤ B'` on `[a, b]`. The proof bounds `|N(f)(ξ)|` by
`C |ξ| (|f| ∗ |f|)(ξ)`, lets the square of the heat factor absorb `|ξ|² (1 + |ξ|²)^{1/2}` at the
cost of `C τ^{-3/2}`, and applies the Schwarz inequality in time with the integrable weight
`(t - s)^{-3/4}`. -/
theorem fracNormSq_varConst_gain {F : ℝ → Space → Coef} {a b : ℝ} (h3 : IsHsCurve 3 F a b)
    (hd : IsVarConstSymbol F a b) (hs : ∀ t ∈ Icc a b, IsSolenoidalSymbol (F t)) {r : ℝ} (hr : 0 ≤ r)
    {B : ℝ} (hB : ∀ s ∈ Icc a b, fracNormSq r (F s) ≤ ENNReal.ofReal B) :
    ∃ B' : ℝ, ∀ t ∈ Icc a b, fracNormSq (r + 1 / 2) (F t - heatPart a (F a) t) ≤ ENNReal.ofReal B' := by
  -- Constants: `CN` for the nonlinear term, `CY` for the weighted convolution, `CH` for the heat
  -- factor, `CW` for `freqL1Norm`, `B3` for `hsNormSq 3`.
  obtain ⟨CN, hCN⟩ := enorm_nonlinSymbol_le
  obtain ⟨CY, hCY⟩ := lintegral_weight_conv_sq_le hr
  obtain ⟨CH, hCH⟩ := heatSymbol_gain_le (b - a)
  obtain ⟨CW, hCW⟩ := freqL1Norm_le_hsNormSq
  obtain ⟨B3, hB3⟩ := hsNormSq_bdd_of_curve h3
  set C0 : ℝ := max CN 0 with hC0def
  have hC0 : 0 ≤ C0 := le_max_right _ _
  -- On `Icc a b`, `freqL1Norm (F s) ^ 2` is at most `ENNReal.ofReal CW ^ 2 * ENNReal.ofReal B3`
  -- (`hW`), through `hsNormSq 2 (F s) ≤ hsNormSq 3 (F s)`.
  have hW : ∀ s ∈ Icc a b, freqL1Norm (F s) ^ 2 ≤ ENNReal.ofReal CW ^ 2 * ENNReal.ofReal B3 := by
    intro s hsm
    have h23 : hsNormSq 2 (F s) ≤ hsNormSq 3 (F s) := by
      rw [← fracNormSq_natCast, ← fracNormSq_natCast]
      exact fracNormSq_mono (by norm_num) _
    calc freqL1Norm (F s) ^ 2 ≤ (ENNReal.ofReal CW * hsNormSq 2 (F s) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hCW _) 2
      _ = ENNReal.ofReal CW ^ 2 * hsNormSq 2 (F s) := by
          rw [mul_pow, ← ENNReal.rpow_natCast (hsNormSq 2 (F s) ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
          norm_num
      _ ≤ ENNReal.ofReal CW ^ 2 * ENNReal.ofReal B3 := by
          gcongr
          exact h23.trans (hB3 s hsm)
  -- By `hCH`, `τ ^ (3 / 8 : ℝ) * heatSymbol τ ξ` squared absorbs
  -- `‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)` at the cost of `τ ^ (-(3 / 4) : ℝ)` (`hreal`).
  have hreal : ∀ τ : ℝ, 0 < τ → τ ≤ b - a → ∀ ξ : Space,
      (1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2) * (τ ^ (3 / 8 : ℝ) * heatSymbol τ ξ * (C0 * ‖ξ‖)) ^ 2 ≤
        C0 ^ 2 * CH * τ ^ (-(3 / 4) : ℝ) * (1 + ‖ξ‖ ^ 2) ^ r := by
    intro τ hτ hτb ξ
    have h1 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hsplit : (1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2) = (1 + ‖ξ‖ ^ 2) ^ r * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_add h1 _ _
    have hsq : (τ ^ (3 / 8 : ℝ)) ^ 2 = τ ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
      norm_num
    have hexp : τ ^ (-(3 / 4) : ℝ) = τ ^ (3 / 4 : ℝ) * τ ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_add hτ]
      norm_num
    have hnn : 0 ≤ C0 ^ 2 * (1 + ‖ξ‖ ^ 2) ^ r * τ ^ (3 / 4 : ℝ) := by positivity
    calc (1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2) * (τ ^ (3 / 8 : ℝ) * heatSymbol τ ξ * (C0 * ‖ξ‖)) ^ 2
        = (C0 ^ 2 * (1 + ‖ξ‖ ^ 2) ^ r * τ ^ (3 / 4 : ℝ)) *
            (‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * heatSymbol τ ξ ^ 2) := by
          rw [hsplit]
          simp only [mul_pow]
          rw [hsq]
          ring
      _ ≤ (C0 ^ 2 * (1 + ‖ξ‖ ^ 2) ^ r * τ ^ (3 / 4 : ℝ)) * (CH * τ ^ (-(3 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hCH τ hτ hτb ξ) hnn
      _ = C0 ^ 2 * CH * τ ^ (-(3 / 4) : ℝ) * (1 + ‖ξ‖ ^ 2) ^ r := by
          rw [hexp]
          ring
  -- The same in `ℝ≥0∞` with the nonlinear term (`hpt1`): `hCN` bounds `‖nonlinSymbol (F s) ξ‖ₑ` by
  -- `C0 * ‖ξ‖` times `∫⁻ η, ‖F s η‖ₑ * ‖F s (ξ - η)‖ₑ`.
  have hpt1 : ∀ s ∈ Icc a b, ∀ τ : ℝ, 0 < τ → τ ≤ b - a → ∀ ξ : Space,
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2)) *
          (ENNReal.ofReal (τ ^ (3 / 8 : ℝ)) * ENNReal.ofReal (heatSymbol τ ξ) *
            ‖nonlinSymbol (F s) ξ‖ₑ) ^ 2 ≤
        ENNReal.ofReal (C0 ^ 2 * CH * τ ^ (-(3 / 4) : ℝ)) *
          (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r) * (∫⁻ η, ‖F s η‖ₑ * ‖F s (ξ - η)‖ₑ) ^ 2) := by
    intro s hsm τ hτ hτb ξ
    have hN : ‖nonlinSymbol (F s) ξ‖ₑ ≤
        ENNReal.ofReal (C0 * ‖ξ‖) * ∫⁻ η, ‖F s η‖ₑ * ‖F s (ξ - η)‖ₑ :=
      (hCN (F s) (h3.1 s hsm).1 (hs s hsm) (h3.1 s hsm).2 ξ).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) _)
    have hh0 : 0 ≤ heatSymbol τ ξ := Real.exp_nonneg _
    have hw0 : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2) := by positivity
    have hA0 : 0 ≤ τ ^ (3 / 8 : ℝ) := Real.rpow_nonneg hτ.le _
    have hY2 : 0 ≤ τ ^ (3 / 8 : ℝ) * heatSymbol τ ξ := mul_nonneg hA0 hh0
    have hY : 0 ≤ τ ^ (3 / 8 : ℝ) * heatSymbol τ ξ * (C0 * ‖ξ‖) :=
      mul_nonneg hY2 (mul_nonneg hC0 (norm_nonneg _))
    have e : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2) *
          (τ ^ (3 / 8 : ℝ) * heatSymbol τ ξ * (C0 * ‖ξ‖)) ^ 2) =
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2)) *
          (ENNReal.ofReal (τ ^ (3 / 8 : ℝ)) * ENNReal.ofReal (heatSymbol τ ξ) *
            ENNReal.ofReal (C0 * ‖ξ‖)) ^ 2 := by
      rw [ENNReal.ofReal_mul hw0, ENNReal.ofReal_pow hY, ENNReal.ofReal_mul hY2, ENNReal.ofReal_mul hA0]
    calc _ ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2)) *
          (ENNReal.ofReal (τ ^ (3 / 8 : ℝ)) * ENNReal.ofReal (heatSymbol τ ξ) *
            (ENNReal.ofReal (C0 * ‖ξ‖) * ∫⁻ η, ‖F s η‖ₑ * ‖F s (ξ - η)‖ₑ)) ^ 2 := by
          gcongr
      _ = ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2) *
            (τ ^ (3 / 8 : ℝ) * heatSymbol τ ξ * (C0 * ‖ξ‖)) ^ 2) *
            (∫⁻ η, ‖F s η‖ₑ * ‖F s (ξ - η)‖ₑ) ^ 2 := by
          rw [e]
          ring
      _ ≤ ENNReal.ofReal (C0 ^ 2 * CH * τ ^ (-(3 / 4) : ℝ) * (1 + ‖ξ‖ ^ 2) ^ r) *
            (∫⁻ η, ‖F s η‖ₑ * ‖F s (ξ - η)‖ₑ) ^ 2 := by
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hreal τ hτ hτb ξ)) _
      _ = _ := by
          rw [ENNReal.ofReal_mul' (by positivity)]
          ring
  set KK : ℝ≥0∞ := ENNReal.ofReal (C0 ^ 2 * CH) *
    (ENNReal.ofReal CY * ENNReal.ofReal B * (ENNReal.ofReal CW ^ 2 * ENNReal.ofReal B3)) with hKK
  have hKKne : KK ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top))
  -- Integrated in `ξ` (`hper`): at most `KK * ENNReal.ofReal (τ ^ (-(3 / 4) : ℝ))`, by the
  -- convolution bound `hCY`, the hypothesis `hB` and `hW`.
  have hper : ∀ s ∈ Icc a b, ∀ τ : ℝ, 0 < τ → τ ≤ b - a →
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2)) *
          (ENNReal.ofReal (τ ^ (3 / 8 : ℝ)) * ENNReal.ofReal (heatSymbol τ ξ) *
            ‖nonlinSymbol (F s) ξ‖ₑ) ^ 2 ≤
        KK * ENNReal.ofReal (τ ^ (-(3 / 4) : ℝ)) := by
    intro s hsm τ hτ hτb
    calc _ ≤ ∫⁻ ξ, ENNReal.ofReal (C0 ^ 2 * CH * τ ^ (-(3 / 4) : ℝ)) *
          (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r) * (∫⁻ η, ‖F s η‖ₑ * ‖F s (ξ - η)‖ₑ) ^ 2) :=
          lintegral_mono fun ξ => hpt1 s hsm τ hτ hτb ξ
      _ = ENNReal.ofReal (C0 ^ 2 * CH * τ ^ (-(3 / 4) : ℝ)) *
          ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r) * (∫⁻ η, ‖F s η‖ₑ * ‖F s (ξ - η)‖ₑ) ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C0 ^ 2 * CH * τ ^ (-(3 / 4) : ℝ)) *
          (ENNReal.ofReal CY * ENNReal.ofReal B * (ENNReal.ofReal CW ^ 2 * ENNReal.ofReal B3)) := by
          gcongr
          refine (hCY (F s) (h3.1 s hsm).1).trans ?_
          gcongr
          · exact hB s hsm
          · exact hW s hsm
      _ = KK * ENNReal.ofReal (τ ^ (-(3 / 4) : ℝ)) := by
          rw [hKK, ENNReal.ofReal_mul' (Real.rpow_nonneg hτ.le _)]
          ring
  -- A measurable `N'` equals `‖nonlinSymbol (F s) ξ‖ₑ` almost everywhere on the product, so for
  -- almost every `s` and `ξ` in either order (`hA`, `hAs`).
  have hM := aemeasurable_enorm_nonlinSymbol h3 hs
  obtain ⟨N', hN'm, hae⟩ := hM
  have hA : ∀ᵐ s ∂(volume.restrict (Icc a b)), ∀ᵐ ξ ∂(volume : Measure Space),
      ‖nonlinSymbol (F s) ξ‖ₑ = N' (s, ξ) :=
    Measure.ae_ae_of_ae_prod (p := fun z : ℝ × Space => ‖nonlinSymbol (F z.1) z.2‖ₑ = N' z) hae
  have hAs : ∀ᵐ ξ ∂(volume : Measure Space), ∀ᵐ s ∂(volume.restrict (Icc a b)),
      ‖nonlinSymbol (F s) ξ‖ₑ = N' (s, ξ) := by
    have h := (Measure.measurePreserving_swap (μ := (volume : Measure Space))
      (ν := volume.restrict (Icc a b))).quasiMeasurePreserving.ae
      (p := fun z : ℝ × Space => ‖nonlinSymbol (F z.1) z.2‖ₑ = N' z) hae
    exact Measure.ae_ae_of_ae_prod
      (p := fun z : Space × ℝ => ‖nonlinSymbol (F z.2) z.1‖ₑ = N' (z.2, z.1)) h
  have hhc : Continuous fun p : ℝ × Space => heatSymbol p.1 p.2 := by
    unfold heatSymbol
    fun_prop
  -- With `KB = ENNReal.ofReal (4 * (b - a) ^ (1 / 4 : ℝ))` the constant `B'` is
  -- `(KB * (KK * KB)).toReal`. From here `t` is fixed in `Icc a b`.
  set KB : ℝ≥0∞ := ENNReal.ofReal (4 * (b - a) ^ (1 / 4 : ℝ)) with hKB
  refine ⟨(KB * (KK * KB)).toReal, fun t ht => ?_⟩
  obtain ⟨hat, htb⟩ := ht
  have hsub : Ioo a t ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right htb)
  -- The integral over `Ioo a t` of `(t - s) ^ (-(3 / 4) : ℝ)` is at most `KB` (`hK2`), and so is
  -- that of the square of `(t - s) ^ (-(3 / 8) : ℝ)` (`hK1`).
  have hK2 : ∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (-(3 / 4) : ℝ)) ≤ KB :=
    (lintegral_Ioo_sub_rpow_le hat).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
        (by norm_num)))
  have hK1 : ∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (-(3 / 8) : ℝ)) ^ 2 ≤ KB := by
    refine le_trans (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hsm => ?_)) hK2
    have h0 : 0 ≤ t - s := by linarith [hsm.2]
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg h0 _), ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have hK1ne : ∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (-(3 / 8) : ℝ)) ^ 2 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK1
  have hm1 : Measurable fun s : ℝ => ENNReal.ofReal ((t - s) ^ (-(3 / 8) : ℝ)) :=
    ((measurable_const.sub measurable_id).pow_const _).ennreal_ofReal
  have hm2 : ∀ ξ : Space, Measurable fun s : ℝ => ENNReal.ofReal ((t - s) ^ (3 / 8 : ℝ)) *
      ENNReal.ofReal (heatSymbol (t - s) ξ) * N' (s, ξ) := fun ξ =>
    ((((measurable_const.sub measurable_id).pow_const _).ennreal_ofReal).mul
      (hhc.measurable.comp ((measurable_const.sub measurable_id).prodMk measurable_const)).ennreal_ofReal).mul
      (hN'm.comp (measurable_id.prodMk measurable_const))
  have hmF : Measurable fun p : Space × ℝ => ENNReal.ofReal ((1 + ‖p.1‖ ^ 2) ^ (r + 1 / 2)) *
      (ENNReal.ofReal ((t - p.2) ^ (3 / 8 : ℝ)) * ENNReal.ofReal (heatSymbol (t - p.2) p.1) *
        N' (p.2, p.1)) ^ 2 :=
    (((measurable_const.add (measurable_fst.norm.pow_const 2)).pow_const _).ennreal_ofReal).mul
      (((((measurable_const.sub measurable_snd).pow_const _).ennreal_ofReal.mul
        (hhc.measurable.comp ((measurable_const.sub measurable_snd).prodMk measurable_fst)).ennreal_ofReal).mul
        (hN'm.comp measurable_swap)).pow_const 2)
  -- By the hypothesis `hd`, `‖(F t - heatPart a (F a) t) ξ‖ₑ` is at most the integral in `s` of the
  -- heat factor times `N' (s, ξ)`, for almost every `ξ`.
  have hpt : ∀ᵐ ξ ∂(volume : Measure Space), ‖(F t - heatPart a (F a) t) ξ‖ₑ ≤
      ∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (-(3 / 8) : ℝ)) *
        (ENNReal.ofReal ((t - s) ^ (3 / 8 : ℝ)) * ENNReal.ofReal (heatSymbol (t - s) ξ) * N' (s, ξ)) := by
    filter_upwards [hAs] with ξ hξ
    have hrep : (F t - heatPart a (F a) t) ξ =
        ∫ s in Ioo a t, ((heatSymbol (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ := by
      rw [Pi.sub_apply, hd t ⟨hat, htb⟩ ξ, heatPart, add_sub_cancel_left,
        intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]
    rw [hrep]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr_ae ?_))
    have hξ' : ∀ᵐ s ∂(volume.restrict (Ioo a t)), ‖nonlinSymbol (F s) ξ‖ₑ = N' (s, ξ) :=
      ae_restrict_of_ae_restrict_of_subset hsub hξ
    filter_upwards [hξ', ae_restrict_mem measurableSet_Ioo] with s hse hsm
    have hpos : 0 < t - s := by linarith [hsm.2]
    have h1 : ENNReal.ofReal ((t - s) ^ (-(3 / 8) : ℝ)) * ENNReal.ofReal ((t - s) ^ (3 / 8 : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos]
      norm_num
    have h2 : ‖((heatSymbol (t - s) ξ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (heatSymbol (t - s) ξ) := by
      have hh : 0 ≤ heatSymbol (t - s) ξ := Real.exp_nonneg _
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hh]
    rw [eNorm_smul, hse, h2, ← mul_assoc, ← mul_assoc, h1, one_mul]
  -- The Cauchy–Schwarz inequality in `s` (`hCst`): the weight `(t - s) ^ (-(3 / 8) : ℝ)` is one
  -- factor, the rest of the integrand of `hpt` the other.
  have hCst : ∀ ξ : Space, (∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (-(3 / 8) : ℝ)) *
        (ENNReal.ofReal ((t - s) ^ (3 / 8 : ℝ)) * ENNReal.ofReal (heatSymbol (t - s) ξ) * N' (s, ξ))) ^ 2 ≤
      (∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (-(3 / 8) : ℝ)) ^ 2) *
        ∫⁻ s in Ioo a t, (ENNReal.ofReal ((t - s) ^ (3 / 8 : ℝ)) *
          ENNReal.ofReal (heatSymbol (t - s) ξ) * N' (s, ξ)) ^ 2 := fun ξ =>
    SobolevSpace.Inequalities.lintegral_mul_sq_le hm1.aemeasurable (hm2 ξ).aemeasurable
  -- For almost every `s` in `Ioo a t` the integral in `ξ` is at most
  -- `KK * ENNReal.ofReal ((t - s) ^ (-(3 / 4) : ℝ))`, by `hper` at the time lag `t - s`.
  have hstep : ∫⁻ s in Ioo a t, ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2)) *
        (ENNReal.ofReal ((t - s) ^ (3 / 8 : ℝ)) * ENNReal.ofReal (heatSymbol (t - s) ξ) * N' (s, ξ)) ^ 2 ≤
      ∫⁻ s in Ioo a t, KK * ENNReal.ofReal ((t - s) ^ (-(3 / 4) : ℝ)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hA, ae_restrict_mem measurableSet_Ioo]
      with s hsA hsm
    calc _ = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2)) *
          (ENNReal.ofReal ((t - s) ^ (3 / 8 : ℝ)) * ENNReal.ofReal (heatSymbol (t - s) ξ) *
            ‖nonlinSymbol (F s) ξ‖ₑ) ^ 2 :=
          lintegral_congr_ae (hsA.mono fun ξ h => by simp only [h])
      _ ≤ _ := hper s (hsub hsm) (t - s) (by linarith [hsm.2]) (by linarith [hsm.1])
  -- Main estimate (`hmain`): `hpt` and `hCst` at each `ξ`, Tonelli to integrate in `ξ` first, then
  -- `hK1`, `hstep` and `hK2` give `KB * (KK * KB)`.
  have hmain : fracNormSq (r + 1 / 2) (F t - heatPart a (F a) t) ≤ KB * (KK * KB) := by
    calc fracNormSq (r + 1 / 2) (F t - heatPart a (F a) t)
        ≤ ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2)) *
            ((∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (-(3 / 8) : ℝ)) ^ 2) *
              ∫⁻ s in Ioo a t, (ENNReal.ofReal ((t - s) ^ (3 / 8 : ℝ)) *
                ENNReal.ofReal (heatSymbol (t - s) ξ) * N' (s, ξ)) ^ 2) := by
          unfold fracNormSq
          refine lintegral_mono_ae (hpt.mono fun ξ hξ => ?_)
          exact mul_le_mul_right ((pow_le_pow_left₀ (by positivity) hξ 2).trans (hCst ξ)) _
      _ = (∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (-(3 / 8) : ℝ)) ^ 2) *
            ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2)) *
              ∫⁻ s in Ioo a t, (ENNReal.ofReal ((t - s) ^ (3 / 8 : ℝ)) *
                ENNReal.ofReal (heatSymbol (t - s) ξ) * N' (s, ξ)) ^ 2 := by
          rw [← lintegral_const_mul' _ _ hK1ne]
          exact lintegral_congr fun ξ => mul_left_comm _ _ _
      _ = (∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (-(3 / 8) : ℝ)) ^ 2) *
            ∫⁻ ξ, ∫⁻ s in Ioo a t, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2)) *
              (ENNReal.ofReal ((t - s) ^ (3 / 8 : ℝ)) *
                ENNReal.ofReal (heatSymbol (t - s) ξ) * N' (s, ξ)) ^ 2 := by
          congr 1
          exact lintegral_congr fun ξ => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = (∫⁻ s in Ioo a t, ENNReal.ofReal ((t - s) ^ (-(3 / 8) : ℝ)) ^ 2) *
            ∫⁻ s in Ioo a t, ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1 / 2)) *
              (ENNReal.ofReal ((t - s) ^ (3 / 8 : ℝ)) *
                ENNReal.ofReal (heatSymbol (t - s) ξ) * N' (s, ξ)) ^ 2 := by
          rw [lintegral_lintegral_swap hmF.aemeasurable]
      _ ≤ KB * ∫⁻ s in Ioo a t, KK * ENNReal.ofReal ((t - s) ^ (-(3 / 4) : ℝ)) :=
          mul_le_mul' hK1 hstep
      _ ≤ KB * (KK * KB) := by
          rw [lintegral_const_mul' _ _ hKKne]
          gcongr
  have hne : KB * (KK * KB) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hKKne ENNReal.ofReal_ne_top)
  rw [ENNReal.ofReal_toReal hne]
  exact hmain

end Breakdown.SmoothFlow
