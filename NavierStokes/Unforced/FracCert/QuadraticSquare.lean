/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCert.StQuadratic
public import NavierStokes.Unforced.FreqTr.GradSixDecay
public import NavierStokes.Unforced.FracCert.DefsLemmas
public import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# The quadratic term of a field of second order is square integrable

## Motivation

The nonlinear term of the steady problem is `G v = (v·∇)v` for a perturbation `(v, G, H)` of
second order. The fixed point treats it as a right side in `L²`. This module proves that it is
in `L²`. It serves the step "a certificate gives a weak rotating profile" of the analogue with
fractional dissipation (question `unforced`).

## The idea

Each column `G eⱼ` of the gradient is in `L²` and has a weak gradient in `L²`, given by `H`.
By the inequality of Sobolev on `ℝ³`, proved here for such fields by mollification and cutoff
from the inequality for `C¹` functions with compact support, the column is in `L⁶`. The
velocity is in `L⁶` by assumption. Then `|G v|² ≤ 9 ∑ᵢ |G eᵢ|² |v|²`, and the elementary
inequality `a² b² ≤ a² + a⁶ + b⁶` bounds each term by integrable functions.

## Main results

* **all** `Breakdown.SteadyCert.quadraticSquareIntegrable`: for every `m` and every field of
  second order `(v, G, H)`, the field `y ↦ G(y) (v(y))` is in `L²`
  (`QuadraticSquareIntegrableStatement`).

The other 6 declarations are private.

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCert.StQuadratic`. The proof uses the
cutoff and a bound of the operator norm from `NavierStokes.Unforced.FreqTr.GradSixDecay`. The
theorem is used in seven other modules, among them `NavierStokes.Unforced.FracCert.ProductSquare`,
`NavierStokes.Unforced.FracCert.HeldResidualLimit`, `NavierStokes.Unforced.FracCert.HeldStateLimitB`
and `NavierStokes.Unforced.FracCert.Main`.

## What stays open

Nothing: the statement is proved for all fields of second order.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal NNReal
open MeasureTheory Filter Topology
open scoped Convolution

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace QuadraticSquareInternal

open Breakdown.Freq.Internal.GradSixDecay

private theorem cutoff_six {f : Space → Space} (hf : ContDiff ℝ ∞ f) {K R : ℝ} (hK0 : 0 ≤ K)
    (hR : 0 < R) (hK : ∀ y, ‖fderiv ℝ (cutoff R) y‖ ≤ K / R) :
    eLpNorm (cutoff R • f) 6 volume ≤
      (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) ((2 : NNReal) : ℝ) : ℝ≥0∞) *
        (eLpNorm (fderiv ℝ f) 2 volume + ENNReal.ofReal (K / R) * eLpNorm f 2 volume) := by
  have hu : ContDiff ℝ 1 (cutoff R • f) :=
    (show ContDiff ℝ ∞ (fun y => cutoff R y • f y) from (cutoff_contDiff R).smul hf).of_le (by simp)
  have hs : HasCompactSupport (cutoff R • f) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space) (2 * R)) fun x hx => by
      simp [cutoff_eq_zero hR (le_of_lt (lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.2 h)))]
  have hg := eLpNorm_le_eLpNorm_fderiv_of_eq volume hu hs (p := 2) (p' := 6) (by norm_num)
    (by simp) (by simp; norm_num)
  have e6 : ((6 : NNReal) : ℝ≥0∞) = 6 := rfl
  have e2 : ((2 : NNReal) : ℝ≥0∞) = 2 := rfl
  rw [e6, e2] at hg
  refine hg.trans (mul_le_mul_right ?_ _)
  have hcd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hcc : Continuous (fun y => ‖fderiv ℝ (cutoff R) y‖ * ‖f y‖) :=
    ((cutoff_contDiff R).continuous_fderiv (by simp)).norm.mul hf.continuous.norm
  calc eLpNorm (fderiv ℝ (cutoff R • f)) 2 volume
      ≤ eLpNorm ((fun y => ‖fderiv ℝ f y‖) + fun y => ‖fderiv ℝ (cutoff R) y‖ * ‖f y‖) 2 volume :=
        eLpNorm_mono_real (hu.continuous_fderiv (by simp)).aestronglyMeasurable fun y => by
          simp only [Pi.add_apply]
          exact norm_fderiv_cutoff_smul_le hf R y
    _ ≤ eLpNorm (fun y => ‖fderiv ℝ f y‖) 2 volume +
          eLpNorm (fun y => ‖fderiv ℝ (cutoff R) y‖ * ‖f y‖) 2 volume :=
        eLpNorm_add_le (by norm_num)
    _ ≤ eLpNorm (fderiv ℝ f) 2 volume + ENNReal.ofReal (K / R) * eLpNorm f 2 volume := by
        rw [eLpNorm_norm _ hcd.aestronglyMeasurable]
        refine add_le_add le_rfl ?_
        calc eLpNorm (fun y => ‖fderiv ℝ (cutoff R) y‖ * ‖f y‖) 2 volume
            ≤ eLpNorm ((K / R) • fun y => ‖f y‖) 2 volume := eLpNorm_mono_real hcc.aestronglyMeasurable fun y => by
              simp only [Pi.smul_apply, smul_eq_mul]
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_right (hK y) (norm_nonneg _)
          _ = ENNReal.ofReal (K / R) * eLpNorm f 2 volume := by
              rw [eLpNorm_const_smul, eLpNorm_norm _ hf.continuous.aestronglyMeasurable,
                Real.eNorm_of_nonneg (by positivity)]

private theorem smooth_six {f : Space → Space} (hf : ContDiff ℝ ∞ f) (h2 : eLpNorm f 2 volume ≠ ⊤) :
    eLpNorm f 6 volume ≤
      (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) ((2 : NNReal) : ℝ) : ℝ≥0∞) *
        eLpNorm (fderiv ℝ f) 2 volume := by
  obtain ⟨K, hK0, hK⟩ := exists_fderiv_cutoff_le
  have hR : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n => by positivity
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 6) (μ := volume)
    (f := fun n : ℕ => cutoff ((n : ℝ) + 1) • f)
    (fun n => ((cutoff_contDiff _).continuous.smul hf.continuous).aestronglyMeasurable) f
    hf.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      show cutoff _ x • f x = f x
      rw [cutoff_eq_one (hR n) (by linarith), one_smul])
  refine hlim.trans ?_
  have h1 : Tendsto (fun n : ℕ => K / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (K / ((n : ℝ) + 1)) * eLpNorm f 2 volume) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr h2)
  have hT := ENNReal.Tendsto.const_mul
    (tendsto_const_nhds (x := eLpNorm (fderiv ℝ f) 2 volume) |>.add h0)
    (Or.inr ENNReal.coe_ne_top)
    (a := (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) ((2 : NNReal) : ℝ) : ℝ≥0∞))
  rw [add_zero] at hT
  rw [← hT.liminf_eq]
  exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n =>
    cutoff_six hf hK0 (hR n) (hK _ (hR n)))

private theorem six_of_weak (g : Space → Space) (c : Fin 3 → Space → Space)
    (hg2 : MemLp g 2 volume) (hc : ∀ j, Integrable (fun y => ‖c j y‖ ^ 2))
    (hw : ∀ ψ : Space → ℝ, IsTestScalar ψ → ∀ j : Fin 3,
      ∫ y, (fderiv ℝ ψ y (unitVector j)) • g y = -∫ y, ψ y • c j y) :
    MemLp g 6 volume := by
  have hloc : LocallyIntegrable g volume := hg2.locallyIntegrable (by norm_num)
  have hgi : Integrable (fun y => ‖g y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).1 hg2
  let φ : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) this]
      linarith⟩
  have hρi : ∀ n, Integrable ((φ n).normed volume) := fun n => (φ n).integrable_normed
  have hwc : ∀ n, ContDiff ℝ ∞ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    fun n => ((φ n).hasCompactSupport_normed).contDiff_convolution_left _ (φ n).contDiff_normed hloc
  have hw2 : ∀ n, MemLp ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 2 volume := by
    intro n
    have hm : AEStronglyMeasurable ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) volume :=
      (hwc n).continuous.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
    exact ((hρi n).integrable_convolution _ hgi).mono' (hm.norm.pow 2) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact normPow_convolution_le (φ n) g 2 (by norm_num) hgi y)
  have hEpt : ∀ n y, ∑ i : Fin 3,
      ‖fderiv ℝ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y (unitVector i)‖ ^ 2 ≤
      ∑ j : Fin 3, ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun z => ‖c j z‖ ^ 2) y := by
    intro n y
    simp only [mollify_fderiv_apply (φ n) g c hloc hw y]
    exact Finset.sum_le_sum fun j _ => normPow_convolution_le (φ n) _ 2 (by norm_num) (hc j) y
  have hSi : ∀ n, Integrable (fun y => ∑ j : Fin 3, ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      fun z => ‖c j z‖ ^ 2) y) := fun n =>
    integrable_finsetSum _ fun j _ => (hρi n).integrable_convolution _ (hc j)
  have hEc : ∀ n, Continuous (fun y => ∑ i : Fin 3,
      ‖fderiv ℝ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y (unitVector i)‖ ^ 2) := by
    intro n
    exact continuous_finsetSum _ fun i _ =>
      ((((hwc n).continuous_fderiv (by simp)).clm_apply continuous_const).norm).pow 2
  have hEi : ∀ n, Integrable (fun y => ∑ i : Fin 3,
      ‖fderiv ℝ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y (unitVector i)‖ ^ 2) :=
    fun n => (hSi n).mono' (hEc n).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
      exact hEpt n y)
  have hEle : ∀ n, ∫ y, ∑ i : Fin 3,
      ‖fderiv ℝ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y (unitVector i)‖ ^ 2 ≤
      ∫ y, ∑ j : Fin 3, ‖c j y‖ ^ 2 := by
    intro n
    refine (integral_mono (hEi n) (hSi n) (hEpt n)).trans_eq ?_
    rw [integral_finsetSum _ fun j _ => (hρi n).integrable_convolution _ (hc j)]
    rw [integral_finsetSum _ fun j _ => hc j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hρi n) (hc j)]
    simp [ContDiffBump.integral_normed]
  set S := (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) ((2 : NNReal) : ℝ) : ℝ≥0∞) with hSdef
  set B := S * ENNReal.ofReal (3 * Real.sqrt (∫ y, ∑ j : Fin 3, ‖c j y‖ ^ 2)) with hB
  have hbound : ∀ n, eLpNorm ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 6 volume ≤ B :=
    fun n => (smooth_six (hwc n) (hw2 n).eLpNorm_ne_top).trans (mul_le_mul_right
      ((eLpNorm_fderiv_le (hwc n) (hEi n)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEle n)) (by norm_num)))) _)
  have hae : ∀ᵐ y ∂volume, Tendsto (fun n =>
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y) atTop (𝓝 (g y)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) (K := 2) ?_ ?_ hloc
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · refine Eventually.of_forall fun n => le_of_eq ?_
      show 1 / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1)))
      field_simp
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 6) (μ := volume)
    (fun n => (hwc n).continuous.aestronglyMeasurable) g hg2.aestronglyMeasurable hae
  have hle : eLpNorm g 6 volume ≤ B :=
    hlim.trans ((Filter.liminf_le_liminf (Eventually.of_forall hbound)).trans (le_of_eq (liminf_const B)))
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))

end QuadraticSquareInternal

open QuadraticSquareInternal

theorem quadraticSquareIntegrable : QuadraticSquareIntegrableStatement := by
  intro m v G H hf
  have hcolm : ∀ j : Fin 3, AEStronglyMeasurable (fun y => G y (unitVector j)) volume := fun j =>
    (ContinuousLinearMap.apply ℝ Space (unitVector j)).continuous.comp_aestronglyMeasurable
      hf.measurable_gradient
  have hcol2 : ∀ j : Fin 3, MemLp (fun y => G y (unitVector j)) 2 volume := by
    intro j
    refine (memLp_two_iff_integrable_sq_norm (hcolm j)).2 ?_
    refine hf.gradient_two.mono' ((hcolm j).norm.pow 2) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Finset.single_le_sum (f := fun i => ‖G y (unitVector i)‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ j)
  have hHc : ∀ k j : Fin 3, Integrable (fun y => ‖H y (unitVector k) (unitVector j)‖ ^ 2) := by
    intro k j
    have hm : AEStronglyMeasurable (fun y => H y (unitVector k) (unitVector j)) volume :=
      ((ContinuousLinearMap.apply ℝ Space (unitVector j)).continuous.comp
        (ContinuousLinearMap.apply ℝ (Space →L[ℝ] Space) (unitVector k)).continuous).comp_aestronglyMeasurable
        hf.measurable_second
    refine hf.second_two.mono' (hm.norm.pow 2) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖H y (unitVector k) (unitVector j)‖ ^ 2
        ≤ ∑ j' : Fin 3, ‖H y (unitVector k) (unitVector j')‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖H y (unitVector k) (unitVector j')‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ j)
      _ ≤ ∑ i : Fin 3, ∑ j' : Fin 3, ‖H y (unitVector i) (unitVector j')‖ ^ 2 :=
          Finset.single_le_sum (f := fun i => ∑ j' : Fin 3, ‖H y (unitVector i) (unitVector j')‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ k)
  have hcol6 : ∀ j : Fin 3, MemLp (fun y => G y (unitVector j)) 6 volume := fun j =>
    six_of_weak _ (fun k y => H y (unitVector k) (unitVector j)) (hcol2 j) (fun k => hHc k j)
      (fun ψ hψ k => hf.weak_second ψ hψ j k)
  have hi2 : ∀ j : Fin 3, Integrable (fun y => ‖G y (unitVector j)‖ ^ 2) := fun j =>
    (memLp_two_iff_integrable_sq_norm (hcol2 j).aestronglyMeasurable).1 (hcol2 j)
  have hi6 : ∀ j : Fin 3, Integrable (fun y => ‖G y (unitVector j)‖ ^ 6) := fun j => by
    have h : MemLp (fun y => G y (unitVector j)) ((6 : ℕ) : ℝ≥0∞) volume := by exact_mod_cast hcol6 j
    exact h.integrable_norm_pow (by norm_num)
  have hv6 : Integrable (fun y => ‖v y‖ ^ 6) := by
    have h : MemLp v ((6 : ℕ) : ℝ≥0∞) volume := by exact_mod_cast hf.velocity_six
    exact h.integrable_norm_pow (by norm_num)
  have hm : AEStronglyMeasurable (fun y => G y (v y)) volume :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hf.measurable_gradient.prodMk hf.measurable_velocity)
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have hdom : Integrable (fun y => 9 * ∑ i : Fin 3,
      (‖G y (unitVector i)‖ ^ 2 + ‖G y (unitVector i)‖ ^ 6 + ‖v y‖ ^ 6)) :=
    (integrable_finsetSum _ fun i _ => ((hi2 i).add (hi6 i)).add hv6).const_mul 9
  refine hdom.mono' (hm.norm.pow 2) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  set s := ∑ i : Fin 3, ‖G y (unitVector i)‖ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
  have h1 : ‖G y (v y)‖ ≤ 3 * Real.sqrt s * ‖v y‖ :=
    ((G y).le_opNorm (v y)).trans (mul_le_mul_of_nonneg_right (Breakdown.Freq.Internal.GradSixDecay.opNorm_le_three_mul (G y)) (norm_nonneg _))
  have h2 : ‖G y (v y)‖ ^ 2 ≤ 9 * (s * ‖v y‖ ^ 2) := by
    calc ‖G y (v y)‖ ^ 2 ≤ (3 * Real.sqrt s * ‖v y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 9 * (s * ‖v y‖ ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hs0]
        ring
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [hs, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => sq_mul_sq_le_add_pow_six (norm_nonneg _)

end SteadyCert

end Breakdown
