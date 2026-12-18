/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.StCornerModesOpen
public import NavierStokes.Unforced.FracCell.LowEntry
public import NavierStokes.Unforced.FracCert.SecondOrderComplete
public import NavierStokes.Unforced.FreqTr.GradSixDecay
public import NavierStokes.Unforced.Uniqueness.CutoffBounds
public import NavierStokes.Unforced.FracCert.DefsLemmas
public import PDE.Analysis.MeasureTheory.Product
public import PDE.Analysis.Scalar.Powers

/-!
# Integrability up to the axis of the modes of the axial derivative

Several data of a cell integrate a gradient mode over strips that reach the axis `r = 0`, without
the weight `r` that square integrability on `ℝ³` provides.
`Breakdown.CellCert.CellFormula.modeHeightAxis` shows that for a field of second order `(v, G, H)`
the modes of the derivative along the axis, `gradMode m n G a 2`, are integrable on
`[0, R] × [-Z, Z]`. The proof puts the column `G e_z`, times a cutoff, in `L⁶` by the Sobolev
inequality. `NavierStokes.Unforced.FracCell.CornerIndependenceParts` and
`NavierStokes.Unforced.FracCell.RadialMixedWeak` use it.

## Motivation

Several data of a cell are integrals of a gradient mode over strips that reach the axis
`r = 0`, without the weight `r`. Square integrability on `ℝ³` gives integrability with the
weight `r` only. This module proves integrability without the weight for the modes of the
derivative along the axis. It serves the analogue with fractional dissipation
(question `unforced`), and the cell layer of the unforced chain reaches it too.

## The idea

For a field of second order the column `G e_z` has a square integrable weak gradient. After
multiplication by a smooth cutoff `χ`, the Sobolev inequality on `ℝ³` puts `χ G e_z` in `L⁶`.
For a function in `L⁶` the elementary bound `t ≤ r^(-1/5) + r t⁶` shows that the angular
integral of its norm is integrable in `(r, z)` near the axis: `r^(-1/5)` is integrable at
`0`, and `r t⁶` integrates to the sixth power of the `L⁶` norm. The mode `gradMode m n G a 2`
is the velocity mode of `G e_z`, and on a bounded rectangle the cutoff is `1`.

## Main results

* **all** `Breakdown.CellCert.CellFormula.modeHeightAxis`: `ModeHeightAxisStatement` holds: for a
  field of second order, every `n`, `a` and all `R`, `Z`, the mode `gradMode m n G a 2` is
  integrable on `[0, R] × [-Z, Z]`.
* **general lemma** `Breakdown.FracInternal.ModeHeightAxis.vel_int`: for `v` in `L⁶` and a
  continuous kernel `φ` with `‖φ θ e‖ ≤ ‖e‖`, the angular integral of `φ θ (v (cylPoint r θ z))` is
  integrable on `[0, R] × [-Z, Z]`.
* **general lemma** `Breakdown.FracInternal.ModeHeightAxis.weighted_int`: for a locally integrable
  `X`, `r` times the angular integral is integrable on `[0, R] × [-Z, Z]`.
* **general lemma** `Breakdown.FracInternal.ModeHeightAxis.half_eq`: for a measurable `g ≥ 0` on
  `ℝ³`, the integral over `r > 0` of `r` times the angular integral of `g (cylPoint r θ z)` is
  `∫ g`.
* **all** `Breakdown.FracInternal.ModeHeightAxis.cut_memLp`,
  `Breakdown.FracInternal.ModeHeightAxis.cut_weak`: for a field of second order and a test
  function `χ` with `|χ| ≤ 1`, `χ G e_z` is in `L⁶`; its weak gradient is
  `∂_j χ G e_z + χ H e_j e_z`.
* **general lemma** `Breakdown.FracInternal.ModeHeightAxis.col_memLp`, `Breakdown.memLp_col2` (in
  `NavierStokes.Unforced.Space.Coord`): the columns of `G` and the entries of `H` are in `L²`.

There are 6 further public lemmas. The 9 private lemmas prove the Sobolev bound in `L⁶` for a
compactly supported function with a square integrable weak gradient, by mollification.

* **general lemma** `Breakdown.SteadyCert.col_six`, in the last section of the file: basic facts
  that several modules use. Each has its own docstring.

## Relations

`Breakdown.CellCert.CellFormula.ModeHeightAxisStatement` is defined in
`NavierStokes.Unforced.FracCell.StCornerModesOpen`. The module uses the cutoff of
`NavierStokes.Unforced.Uniqueness.CutoffBounds` and auxiliary lemmas of
`NavierStokes.Unforced.FreqTr.GradSixDecay`; the Sobolev inequality is the one of Mathlib.
Among the modules that import it, `modeHeightAxis` is
used by `NavierStokes.Unforced.FracCell.CornerIndependenceParts` and by the modules
`StrainFace*`, and `weighted_int` by `NavierStokes.Unforced.FracCell.HeightModeWeak` and
modules of `CertCell`.

The module uses the shared lemmas `PDE.Analysis.le_rpow_neg_add_mul_pow_six` of
`PDE.Analysis.Scalar.Powers`.

## What stays open

Nothing: the statement is proved for every field of second order.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal NNReal
open MeasureTheory Filter Topology
open scoped Convolution

noncomputable section

namespace Breakdown.SteadyCert.ModeHeightAxisInternal

open Breakdown.Freq.Internal.GradSixDecay


theorem six_bound_of_compact (g : Space → Space) (c : Fin 3 → Space → Space) (E : Space → ℝ)
    (hg2 : MemLp g 2 volume) (hgc : HasCompactSupport g) (hE : Integrable E)
    (hdom : ∀ z, ∑ j : Fin 3, ‖c j z‖ ^ 2 ≤ E z)
    (hw : ∀ ψ : Space → ℝ, IsTestScalar ψ → ∀ j : Fin 3,
      ∫ y, (fderiv ℝ ψ y (unitVector j)) • g y = -∫ y, ψ y • c j y) :
    eLpNorm g 6 volume ≤
      (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) ((2 : NNReal) : ℝ) : ℝ≥0∞) *
        ENNReal.ofReal (3 * Real.sqrt (∫ y, E y)) := by
  have hloc : LocallyIntegrable g volume := hg2.locallyIntegrable (by norm_num)
  have hcE : ∀ j z, ‖c j z‖ ^ 2 ≤ E z := fun j z =>
    (Finset.single_le_sum (f := fun i => ‖c i z‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ j)).trans (hdom z)
  let φ : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) this]
      linarith⟩
  have hρi : ∀ n, Integrable ((φ n).normed volume) := fun n => (φ n).integrable_normed
  have hwc : ∀ n, ContDiff ℝ ∞ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    fun n => ((φ n).hasCompactSupport_normed).contDiff_convolution_left _ (φ n).contDiff_normed hloc
  have hw6 : ∀ n, MemLp ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 6 volume :=
    fun n => (hwc n).continuous.memLp_of_hasCompactSupport
      (((φ n).hasCompactSupport_normed).convolution _ hgc)
  have hEpt : ∀ n y, ∑ i : Fin 3,
      ‖fderiv ℝ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y (unitVector i)‖ ^ 2 ≤
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] E) y := by
    intro n y
    simp only [mollify_fderiv_apply (φ n) g c hloc hw y]
    exact (Finset.sum_le_sum fun j _ =>
      normPow_conv_le_of_dom (φ n) (c j) E hE 2 (by norm_num) (hcE j) y).trans
        (conv_sum_le (φ n) c E hE hdom y)
  have hSi : ∀ n, Integrable ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] E) :=
    fun n => (hρi n).integrable_convolution _ hE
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
      ∫ y, E y := by
    intro n
    refine (integral_mono (hEi n) (hSi n) (hEpt n)).trans_eq ?_
    rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hρi n) hE]
    simp [ContDiffBump.integral_normed]
  set S := (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) ((2 : NNReal) : ℝ) : ℝ≥0∞)
    with hSdef
  set B := S * ENNReal.ofReal (3 * Real.sqrt (∫ y, E y)) with hB
  have hbound : ∀ n, eLpNorm ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 6 volume ≤ B :=
    fun n => (smooth_six_of_six (hwc n) (hw6 n)).trans (mul_le_mul_right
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
  exact hlim.trans ((Filter.liminf_le_liminf (Eventually.of_forall hbound)).trans
    (le_of_eq (liminf_const B)))


end Breakdown.SteadyCert.ModeHeightAxisInternal

namespace Breakdown.FracInternal.ModeHeightAxis

open Set Real
open Breakdown.SteadyCert Breakdown.CellCert Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a measurable `g ≥ 0` on `ℝ³`, the integral over `r > 0` and all `z` of `r` times the angular
integral of `g (cylPoint r θ z)` is `∫ g`. -/
theorem half_eq (g : Space → ENNReal) (hgm : AEMeasurable g volume) :
    ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal p.1 *
      ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) = ∫⁻ y, g y := by
  rw [← key g, muU_def, lintegral_prod]
  · congr 1; funext p
    dsimp only
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  · exact (ENNReal.measurable_ofReal.comp measurable_fst.fst).aemeasurable.mul
      (hgm.comp_quasiMeasurePreserving (muU_def ▸ qmp))

/-- For a locally integrable `X`, `r` times an angular integral of `X` is integrable on
`[0, R] × [-Z, Z]`. The angular integral is that of `φ θ (X (cylPoint r θ z))` over `θ`, for a
continuous kernel `φ` with `‖φ θ e‖ ≤ ‖e‖`. -/
theorem weighted_int (R Z : ℝ) {X : Space → E} (hX : LocallyIntegrable X volume)
    (φ : ℝ → E → ℂ) (hφc : Continuous (fun q : ℝ × E => φ q.1 q.2)) (hφb : ∀ θ e, ‖φ θ e‖ ≤ ‖e‖) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * ∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2)))
      (Icc 0 R ×ˢ Icc (-Z) Z) := by
  have hXm := hX.aestronglyMeasurable
  have hF := CellCert.CellAnalysis.kmeas hXm φ hφc
  have hS : MeasurableSet (Icc (0 : ℝ) R ×ˢ Icc (-Z) Z) := measurableSet_Icc.prod measurableSet_Icc
  set ρ : ℝ := 2 * |R| + |Z| with hρ
  set g : Space → ENNReal := (Metric.closedBall (0 : Space) ρ).indicator (fun y => ‖X y‖ₑ) with hg_def
  have hball : ∀ p ∈ Icc (0 : ℝ) R ×ˢ Icc (-Z) Z, ∀ θ,
      cylPoint p.1 θ p.2 ∈ Metric.closedBall (0 : Space) ρ := by
    intro p hp θ
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (CellCert.CellAnalysis.cyl_norm _ _ _).trans ?_
    have h1 : |p.1| ≤ |R| := by rw [abs_of_nonneg hp.1.1]; exact hp.1.2.trans (le_abs_self R)
    have h2 : |p.2| ≤ |Z| := abs_le.2 ⟨by linarith [hp.2.1, le_abs_self Z], hp.2.2.trans (le_abs_self Z)⟩
    rw [hρ]
    linarith
  have hpt : ∀ p ∈ Icc (0 : ℝ) R ×ˢ Icc (-Z) Z,
      ‖(p.1 : ℂ) * ∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2))‖ₑ ≤
        ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
    intro p hp
    have hi : ‖∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2))‖ₑ ≤
        ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun θ => ?_)
      rw [hg_def, Set.indicator_of_mem (hball p hp θ), ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hφb θ _)
    have hw : ‖((p.1 : ℝ) : ℂ)‖ₑ = ENNReal.ofReal p.1 := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1.1]
    rw [eNorm_mul, hw]
    exact mul_le_mul' le_rfl hi
  have hgm : AEMeasurable g volume := hXm.eNorm.indicator measurableSet_closedBall
  have hfin : ∫⁻ y, g y < ⊤ := by
    rw [hg_def, lintegral_indicator measurableSet_closedBall]
    exact (hX.integrableOn_isCompact (isCompact_closedBall 0 ρ)).2
  refine ⟨(Complex.continuous_ofReal.comp continuous_fst).aestronglyMeasurable.mul
    (hF.mono_measure (restrict_Icc_prod_le_restrict_Ioi_prod R Z)), ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt ?_ hfin
  calc ∫⁻ p in Icc (0 : ℝ) R ×ˢ Icc (-Z) Z,
        ‖(p.1 : ℂ) * ∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2))‖ₑ
      ≤ ∫⁻ p in Icc (0 : ℝ) R ×ˢ Icc (-Z) Z,
          ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := setLIntegral_mono' hS hpt
    _ ≤ ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := lintegral_mono' (restrict_Icc_prod_le_restrict_Ioi_prod R Z) le_rfl
    _ = ∫⁻ y, g y := half_eq g hgm

theorem pt_bound (r : ℝ) (hr : 0 < r) (φ : ℝ → Space → ℂ) (hφb : ∀ θ e, ‖φ θ e‖ ≤ ‖e‖) (θ : ℝ) (u : Space) :
    ‖φ θ u‖ₑ ≤ ENNReal.ofReal (r ^ (-(1 / 5 : ℝ))) + ENNReal.ofReal r * ‖u‖ₑ ^ 6 := by
  have h := (hφb θ u).trans (le_rpow_neg_add_mul_pow_six r ‖u‖ hr)
  calc ‖φ θ u‖ₑ = ENNReal.ofReal ‖φ θ u‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (r ^ (-(1 / 5 : ℝ)) + r * ‖u‖ ^ 6) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal (r ^ (-(1 / 5 : ℝ))) + ENNReal.ofReal r * ‖u‖ₑ ^ 6 := by
      rw [ENNReal.ofReal_add (Real.rpow_nonneg hr.le _) (by positivity), ENNReal.ofReal_mul hr.le,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- For `v` in `L⁶` and a continuous kernel `φ` with `‖φ θ e‖ ≤ ‖e‖`, the angular integral of
`φ θ (v (cylPoint r θ z))` is integrable on `[0, R] × [-Z, Z]`. -/
theorem vel_int (R Z : ℝ) {v : Space → Space} (hv : MemLp v 6 volume) (φ : ℝ → Space → ℂ)
    (hφc : Continuous (fun q : ℝ × Space => φ q.1 q.2)) (hφb : ∀ θ e, ‖φ θ e‖ ≤ ‖e‖) :
    IntegrableOn (fun p : ℝ × ℝ => ∫ θ in Ioo (-π) π, φ θ (v (cylPoint p.1 θ p.2)))
      (Icc 0 R ×ˢ Icc (-Z) Z) := by
  have hvm := hv.aestronglyMeasurable
  have hF := CellCert.CellAnalysis.kmeas hvm φ hφc
  have hS : MeasurableSet (Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z) := measurableSet_Ioc.prod measurableSet_Icc
  have hSI : (Icc (0 : ℝ) R ×ˢ Icc (-Z) Z : Set (ℝ × ℝ)) =ᵐ[volume] Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z :=
    Measure.set_prod_ae_eq Ioc_ae_eq_Icc.symm .rfl
  refine IntegrableOn.congr_set_ae ?_ hSI
  have hsub : Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1.1, trivial⟩
  set g : Space → ENNReal := fun y => ‖v y‖ₑ ^ 6 with hg_def
  have hgm : AEMeasurable g volume := hvm.eNorm.pow_const 6
  have hfin : ∫⁻ y, g y < ⊤ := by
    have h6 : Integrable (fun y => ‖v y‖ ^ 6) :=
      (show MemLp v ((6 : ℕ) : ENNReal) volume by exact_mod_cast hv).integrable_norm_pow (by norm_num)
    have := h6.hasFiniteIntegral
    unfold HasFiniteIntegral at this
    simpa only [eNorm_pow, eNorm_norm, hg_def] using this
  have hP : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ (-(1 / 5 : ℝ))) (Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z) := by
    have h1 : IntegrableOn (fun r : ℝ => r ^ (-(1 / 5 : ℝ))) (Ioc 0 R) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (by norm_num : (-1 : ℝ) < -(1 / 5))).1
    have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-Z) Z) := integrableOn_const (by simp)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa using h1.mul_prod h2
  have hpt : ∀ p ∈ Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z,
      ‖∫ θ in Ioo (-π) π, φ θ (v (cylPoint p.1 θ p.2))‖ₑ ≤
        ENNReal.ofReal (2 * π) * ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ +
          ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
    intro p hp
    have hr : 0 < p.1 := hp.1.1
    have hc : ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ = ENNReal.ofReal (p.1 ^ (-(1 / 5 : ℝ))) :=
      eNorm_eq_ofReal (Real.rpow_nonneg hr.le _)
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ θ in Ioo (-π) π, ‖φ θ (v (cylPoint p.1 θ p.2))‖ₑ
        ≤ ∫⁻ θ in Ioo (-π) π, (ENNReal.ofReal (p.1 ^ (-(1 / 5 : ℝ))) +
            ENNReal.ofReal p.1 * g (cylPoint p.1 θ p.2)) :=
          lintegral_mono fun θ => pt_bound p.1 hr φ hφb θ _
      _ = ENNReal.ofReal (2 * π) * ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ +
          ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Real.volume_Ioo, hc,
            show π - -π = 2 * π by ring]
          ring
  have hA : ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z, ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ < ⊤ := hP.2
  have hB : ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z,
      ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) < ⊤ := by
    refine lt_of_le_of_lt ?_ hfin
    rw [← half_eq g hgm]
    exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  refine ⟨hF.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
  unfold HasFiniteIntegral
  have hm1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (2 * π) * ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ :=
    measurable_const.mul (measurable_fst.pow_const _).eNorm
  calc ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z, ‖∫ θ in Ioo (-π) π, φ θ (v (cylPoint p.1 θ p.2))‖ₑ
      ≤ ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z, (ENNReal.ofReal (2 * π) * ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ +
          ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) := setLIntegral_mono' hS hpt
    _ = ENNReal.ofReal (2 * π) * (∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z, ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ) +
          ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z,
            ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
        rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA, hB⟩



theorem col_memLp {G : Space → (Space →L[ℝ] Space)} (hG1 : AEStronglyMeasurable G volume)
    (hG2 : Integrable (fun y => entrySq (G y))) (i : Fin 3) :
    MemLp (fun y => G y (unitVector i)) 2 volume := by
  have hm : AEStronglyMeasurable (fun y => G y (unitVector i)) volume :=
    (continuous_id.clm_apply continuous_const).comp_aestronglyMeasurable hG1
  refine (memLp_two_iff_integrable_sq_norm hm).2 (hG2.mono' (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact Finset.single_le_sum (f := fun i' => ‖G y (unitVector i')‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ i)

theorem test_bounded {χ : Space → ℝ} (hχ : IsTestScalar χ) : ∃ K, 0 ≤ K ∧ ∀ y, ‖fderiv ℝ χ y‖ ≤ K := by
  obtain ⟨K, hK⟩ := (hχ.1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχ.2.fderiv (𝕜 := ℝ))
  exact ⟨max K 0, le_max_right _ _, fun y => (hK y).trans (le_max_left _ _)⟩

theorem cut_weak {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H)
    {χ : Space → ℝ} (hχ : IsTestScalar χ) (ψ : Space → ℝ) (hψ : IsTestScalar ψ) (j : Fin 3) :
    ∫ y, (fderiv ℝ ψ y (unitVector j)) • (χ y • G y axialUnit) =
      -∫ y, ψ y • ((fderiv ℝ χ y (unitVector j)) • G y axialUnit + χ y • H y (unitVector j) axialUnit) := by
  have hw : LocallyIntegrable (fun y => G y axialUnit) volume :=
    (col_memLp hs.measurable_gradient hs.gradient_two 2).locallyIntegrable (by norm_num)
  have hh : LocallyIntegrable (fun y => H y (unitVector j) axialUnit) volume := by
    rw [CellCert.CellAnalysis.axialUnit_eq]
    exact (memLp_col2 hs.measurable_second hs.second_two j 2).locallyIntegrable (by norm_num)
  have hpc : IsTestScalar (fun y => ψ y * χ y) := ⟨hψ.1.mul hχ.1, hψ.2.mul_right⟩
  have hd : ∀ y, fderiv ℝ (fun y => ψ y * χ y) y (unitVector j) =
      ψ y * fderiv ℝ χ y (unitVector j) + χ y * fderiv ℝ ψ y (unitVector j) := by
    intro y
    show fderiv ℝ (ψ * χ) y (unitVector j) = _
    rw [fderiv_mul ((hψ.1.differentiable (by simp)) y) ((hχ.1.differentiable (by simp)) y)]
    simp
  have hws := hs.weak_second _ hpc 2 j
  rw [← CellCert.CellAnalysis.axialUnit_eq] at hws
  have hcψ : Continuous (fun y => fderiv ℝ ψ y (unitVector j)) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcχ : Continuous (fun y => fderiv ℝ χ y (unitVector j)) :=
    (hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsψ : HasCompactSupport (fun y => fderiv ℝ ψ y (unitVector j)) := hψ.2.fderiv_apply (𝕜 := ℝ) _
  have hsχ : HasCompactSupport (fun y => fderiv ℝ χ y (unitVector j)) := hχ.2.fderiv_apply (𝕜 := ℝ) _
  have i1 : Integrable (fun y => fderiv ℝ (fun y => ψ y * χ y) y (unitVector j) • G y axialUnit) :=
    hw.integrable_smul_left_of_hasCompactSupport
      ((hpc.1.continuous_fderiv (by simp)).clm_apply continuous_const) (hpc.2.fderiv_apply (𝕜 := ℝ) _)
  have i2 : Integrable (fun y => (ψ y * fderiv ℝ χ y (unitVector j)) • G y axialUnit) :=
    hw.integrable_smul_left_of_hasCompactSupport (hψ.1.continuous.mul hcχ) (hψ.2.mul_right)
  have i3 : Integrable (fun y => (ψ y * χ y) • H y (unitVector j) axialUnit) :=
    hh.integrable_smul_left_of_hasCompactSupport hpc.1.continuous hpc.2
  have e1 : ∀ y, (fderiv ℝ ψ y (unitVector j)) • (χ y • G y axialUnit) =
      fderiv ℝ (fun y => ψ y * χ y) y (unitVector j) • G y axialUnit -
        (ψ y * fderiv ℝ χ y (unitVector j)) • G y axialUnit := by
    intro y
    rw [hd, smul_smul, ← sub_smul]
    congr 1
    ring
  have e2 : ∀ y, ψ y • ((fderiv ℝ χ y (unitVector j)) • G y axialUnit + χ y • H y (unitVector j) axialUnit) =
      (ψ y * fderiv ℝ χ y (unitVector j)) • G y axialUnit + (ψ y * χ y) • H y (unitVector j) axialUnit := by
    intro y
    rw [smul_add, smul_smul, smul_smul]
  simp_rw [e1, e2]
  rw [integral_sub i1 i2, integral_add i2 i3, hws]
  abel

theorem cut_memLp {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H)
    {χ : Space → ℝ} (hχ : IsTestScalar χ) (hχ1 : ∀ y, |χ y| ≤ 1) :
    MemLp (fun y => χ y • G y axialUnit) 6 volume := by
  have hw2 : MemLp (fun y => G y axialUnit) 2 volume :=
    col_memLp hs.measurable_gradient hs.gradient_two 2
  have hg2 : MemLp (fun y => χ y • G y axialUnit) 2 volume :=
    hw2.of_le (hχ.1.continuous.aestronglyMeasurable.smul hw2.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 y))
  have hgc : HasCompactSupport (fun y => χ y • G y axialUnit) := hχ.2.smul_right
  obtain ⟨K, hK0, hK⟩ := test_bounded hχ
  set c : Fin 3 → Space → Space := fun j y =>
    (fderiv ℝ χ y (unitVector j)) • G y axialUnit + χ y • H y (unitVector j) axialUnit with hc
  have hcm : ∀ j, MemLp (c j) 2 volume := by
    intro j
    have hh : MemLp (fun y => H y (unitVector j) axialUnit) 2 volume := by
      rw [CellCert.CellAnalysis.axialUnit_eq]
      exact memLp_col2 hs.measurable_second hs.second_two j 2
    have hcχ : Continuous (fun y => fderiv ℝ χ y (unitVector j)) :=
      (hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    refine MemLp.add ?_ ?_
    · refine hw2.of_le_mul (c := K) (hcχ.aestronglyMeasurable.smul hw2.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖fderiv ℝ χ y (unitVector j)‖ ≤ ‖fderiv ℝ χ y‖ * ‖unitVector j‖ := (fderiv ℝ χ y).le_opNorm _
        _ = ‖fderiv ℝ χ y‖ := by simp [unitVector]
        _ ≤ K := hK y
    · refine hh.of_le (hχ.1.continuous.aestronglyMeasurable.smul hh.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 y)
  have hE : Integrable (fun y => ∑ j : Fin 3, ‖c j y‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => (memLp_two_iff_integrable_sq_norm (hcm j).aestronglyMeasurable).1 (hcm j)
  have hb := Breakdown.SteadyCert.ModeHeightAxisInternal.six_bound_of_compact (fun y => χ y • G y axialUnit) c (fun y => ∑ j : Fin 3, ‖c j y‖ ^ 2)
    hg2 hgc hE (fun z => le_rfl) (fun ψ hψ j => cut_weak hs hχ ψ hψ j)
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))

theorem kernel_axial (m : ℕ) (n : ℤ) (a : Fin 3) (θ : ℝ) (M : Space →L[ℝ] Space) :
    gradKernel m n a 2 θ M = velKernel m n a θ (M axialUnit) := by
  unfold gradKernel velKernel
  congr 2
  fin_cases a <;> rfl

end Breakdown.FracInternal.ModeHeightAxis

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis
open Set Real
open Breakdown.FracInternal.ModeHeightAxis Breakdown.CellCert.CellAnalysis.LowEntry.Internal

theorem modeHeightAxis : ModeHeightAxisStatement := by
  intro m v G H hs n a R Z
  set ρ : ℝ := 2 * |R| + |Z| + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hχ : IsTestScalar (radialCutoff ρ) := ⟨contDiff_radialCutoff hρ0, hasCompactSupport_radialCutoff hρ0⟩
  have hχ1 : ∀ y, |radialCutoff ρ y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (radialCutoff_nonneg ρ y)]
    exact radialCutoff_le_one ρ y
  have h6 := cut_memLp hs hχ hχ1
  have hint := (vel_int R Z h6 (velKernel m n a) (velKernel_cont m n a) (velKernel_bound m n a)).const_mul
    (1 / (2 * π) : ℂ)
  refine IntegrableOn.congr_fun hint (fun p hp => ?_) (measurableSet_Icc.prod measurableSet_Icc)
  rw [gradMode_eq m n G a 2 p]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
  have hn : ‖cylPoint p.1 θ p.2‖ ≤ ρ := by
    refine (CellAnalysis.cyl_norm _ _ _).trans ?_
    have h1 : |p.1| ≤ |R| := by rw [abs_of_nonneg hp.1.1]; exact hp.1.2.trans (le_abs_self R)
    have h2 : |p.2| ≤ |Z| := abs_le.2 ⟨by linarith [hp.2.1, le_abs_self Z, neg_abs_le Z], hp.2.2.trans (le_abs_self Z)⟩
    rw [hρ]
    linarith
  simp only [radialCutoff_eq_one hρ0 hn, one_smul, kernel_axial]

end Breakdown.CellCert.CellFormula

/-! ### Lemmas shared by several modules -/

namespace Breakdown.SteadyCert

open MeasureTheory Filter Topology Set Real in
open scoped ContDiff ENNReal NNReal Convolution in
/-- Assume `IsSecondOrderField m v G H` and let `χ` be a test scalar (`IsTestScalar χ`) with
`|χ y| ≤ 1` for all `y`. Then for every `i` the function `y ↦ χ y • G y (unitVector i)` is in
`L⁶` of `ℝ³`. It is in `L²` with compact support and has a weak gradient in `L²`, so the
Sobolev inequality applies. -/
theorem col_six {m : ℕ} {v : Breakdown.Space → Breakdown.Space} {G : Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space)}
    {H : Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space →L[ℝ] Breakdown.Space)} (hs : IsSecondOrderField m v G H)
    {χ : Breakdown.Space → ℝ} (hχ : IsTestScalar χ) (hχ1 : ∀ y, |χ y| ≤ 1) (i : Fin 3) :
    MemLp (fun y => χ y • G y (unitVector i)) 6 volume := by
  have hw2 : MemLp (fun y => G y (unitVector i)) 2 volume :=
    memLp_col hs.measurable_gradient hs.gradient_two i
  have hg2 : MemLp (fun y => χ y • G y (unitVector i)) 2 volume :=
    hw2.of_le (hχ.1.continuous.aestronglyMeasurable.smul hw2.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 y))
  have hgc : HasCompactSupport (fun y => χ y • G y (unitVector i)) := hχ.2.smul_right
  obtain ⟨K, hK0, hK⟩ := FracInternal.ModeHeightAxis.test_bounded hχ
  set c : Fin 3 → Breakdown.Space → Breakdown.Space := fun j y =>
    (fderiv ℝ χ y (unitVector j)) • G y (unitVector i) + χ y • H y (unitVector j) (unitVector i) with hc
  have hcm : ∀ j, MemLp (c j) 2 volume := by
    intro j
    have hh : MemLp (fun y => H y (unitVector j) (unitVector i)) 2 volume :=
      memLp_col2 hs.measurable_second hs.second_two j i
    have hcχ : Continuous (fun y => fderiv ℝ χ y (unitVector j)) :=
      (hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    refine MemLp.add ?_ ?_
    · refine hw2.of_le_mul (c := K) (hcχ.aestronglyMeasurable.smul hw2.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖fderiv ℝ χ y (unitVector j)‖ ≤ ‖fderiv ℝ χ y‖ * ‖unitVector j‖ := (fderiv ℝ χ y).le_opNorm _
        _ = ‖fderiv ℝ χ y‖ := by simp [unitVector]
        _ ≤ K := hK y
    · refine hh.of_le (hχ.1.continuous.aestronglyMeasurable.smul hh.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 y)
  have hE : Integrable (fun y => ∑ j : Fin 3, ‖c j y‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => (memLp_two_iff_integrable_sq_norm (hcm j).aestronglyMeasurable).1 (hcm j)
  have hb := ModeHeightAxisInternal.six_bound_of_compact
    (fun y => χ y • G y (unitVector i)) c (fun y => ∑ j : Fin 3, ‖c j y‖ ^ 2)
    hg2 hgc hE (fun z => le_rfl) (fun ψ hψ j => col_weak hs hχ i ψ hψ j)
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))

end Breakdown.SteadyCert
