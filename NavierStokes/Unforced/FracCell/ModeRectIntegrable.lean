/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.RelSideSplit
public import NavierStokes.Unforced.FracCell.ModeHeightAxis
import PDE.Analysis.Scalar.Powers

/-!
# Velocity and gradient modes are integrable on the rectangle of a cell, without a weight

Some data of a cell integrate velocity and gradient modes without the weight `r`, which at the axis
is more than square integrability on `ℝ³` gives. `Breakdown.CellCert.CellFormula.modeRectIntegrable`
proves the integrability: for a layout with `IsCellLayout` and an admissible `x`, the modes
`L.velMode n x a` and `L.gradModeOf n x a b` are integrable on the rectangle of the cell. The
velocity is in `L⁶`, and so is the gradient times a cutoff (`op_six`), and `six_int` turns `L⁶` into
integrability up to the axis. `NavierStokes.Unforced.FracCell.CellAnalysisAssembly` uses the
theorem.

## Motivation

The data of a field in a cell layout are integrals of its velocity and gradient modes over
the rectangle and over strips, some without the weight `r`. For cells that touch the axis
this is more than square integrability on `ℝ³` gives. This module proves the integrability
(`ModeRectIntegrableStatement`). It serves the analogue with fractional dissipation
(question `unforced`), and the cell layer of the unforced chain reaches it too.

## The idea

A function in `L⁶(ℝ³)` has angular integrals that are integrable in `(r, z)` up to the axis:
pointwise `t ≤ r^(-1/5) + r t⁶`, the first term is integrable at `r = 0`, and the second
integrates to the sixth power of the norm in cylindrical coordinates. The velocity of a field
of second order is in `L⁶`. Its gradient `G` is square integrable with a square integrable
weak derivative `H`; times a smooth cutoff `χ` it has compact support, and the Sobolev
inequality on `ℝ³` puts `χ G` in `L⁶`. On a bounded rectangle the cutoff is `1`.

## Main results

* **all** `Breakdown.CellCert.CellFormula.modeRectIntegrable`: `ModeRectIntegrableStatement`
  holds: for a layout with `IsCellLayout`, an admissible `x`, every `n` and all `a`, `b`, the
  modes `L.velMode n x a` and `L.gradModeOf n x a b` are integrable on the rectangle of the cell.
* **general lemma** `Breakdown.FracInternal.ModeRectIntegrable.six_int`: for `X` in `L⁶` with values
  in a normed space and a continuous kernel `φ` with `‖φ θ e‖ ≤ ‖e‖`, the angular integral of
  `φ θ (X (cylPoint r θ z))` is integrable on `[0, R] × [-Z, Z]`.
* **all** `Breakdown.FracInternal.ModeRectIntegrable.op_six`, `Breakdown.SteadyCert.col_six` (in
  `NavierStokes.Unforced.FracCell.ModeHeightAxis`): for a field of second order and a test function
  `χ` with `|χ| ≤ 1`, `χ G` and each column `χ G e_b` are in `L⁶`.

There are 2 further public lemmas.

## Relations

`Breakdown.CellCert.CellFormula.ModeRectIntegrableStatement` is defined in
`NavierStokes.Unforced.FracCell.RelSideSplit`. The module uses
`NavierStokes.Unforced.FracCell.ModeHeightAxis`, in particular the Sobolev bound
`Breakdown.SteadyCert.ModeHeightAxisInternal.six_bound_of_compact`.
`modeRectIntegrable` is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`; `six_int` and `op_six` are used by
`NavierStokes.Unforced.FracCell.ModeStripIntegrable`,
`NavierStokes.Unforced.FracCell.MeshDataAffineModes`, `NavierStokes.Unforced.FracCell.RadialTrace`
and modules of `CertCell`.

The module uses the shared lemma `Breakdown.CellCert.CellAnalysis.rect_sub` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

Nothing: the statement is proved for every admissible field.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal NNReal
open MeasureTheory Filter Topology
open scoped Convolution

noncomputable section

namespace Breakdown.FracInternal.ModeRectIntegrable

open Set Real
open Breakdown.SteadyCert Breakdown.CellCert Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal
open Breakdown.FracInternal.ModeHeightAxis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pt_bound_gen (r : ℝ) (hr : 0 < r) (φ : ℝ → E → ℂ) (hφb : ∀ θ e, ‖φ θ e‖ ≤ ‖e‖) (θ : ℝ) (u : E) :
    ‖φ θ u‖ₑ ≤ ENNReal.ofReal (r ^ (-(1 / 5 : ℝ))) + ENNReal.ofReal r * ‖u‖ₑ ^ 6 := by
  have h := (hφb θ u).trans (le_rpow_neg_add_mul_pow_six r ‖u‖ hr)
  calc ‖φ θ u‖ₑ = ENNReal.ofReal ‖φ θ u‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (r ^ (-(1 / 5 : ℝ)) + r * ‖u‖ ^ 6) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal (r ^ (-(1 / 5 : ℝ))) + ENNReal.ofReal r * ‖u‖ₑ ^ 6 := by
      rw [ENNReal.ofReal_add (Real.rpow_nonneg hr.le _) (by positivity), ENNReal.ofReal_mul hr.le,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- For `X` in `L⁶` with values in a normed space, angular integrals of `X` are integrable up to the
axis, without the weight `r`. Precisely, for a continuous kernel `φ` with `‖φ θ e‖ ≤ ‖e‖`, the
angular integral of `φ θ (X (cylPoint r θ z))` is integrable on `[0, R] × [-Z, Z]`. -/
theorem six_int (R Z : ℝ) {X : Space → E} (hv : MemLp X 6 volume) (φ : ℝ → E → ℂ)
    (hφc : Continuous (fun q : ℝ × E => φ q.1 q.2)) (hφb : ∀ θ e, ‖φ θ e‖ ≤ ‖e‖) :
    IntegrableOn (fun p : ℝ × ℝ => ∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2)))
      (Icc 0 R ×ˢ Icc (-Z) Z) := by
  have hvm := hv.aestronglyMeasurable
  have hF := CellCert.CellAnalysis.kmeas hvm φ hφc
  have hS : MeasurableSet (Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z) := measurableSet_Ioc.prod measurableSet_Icc
  have hSI : (Icc (0 : ℝ) R ×ˢ Icc (-Z) Z : Set (ℝ × ℝ)) =ᵐ[volume] Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z :=
    Measure.set_prod_ae_eq Ioc_ae_eq_Icc.symm .rfl
  refine IntegrableOn.congr_set_ae ?_ hSI
  have hsub : Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1.1, trivial⟩
  set g : Space → ENNReal := fun y => ‖X y‖ₑ ^ 6 with hg_def
  have hgm : AEMeasurable g volume := hvm.eNorm.pow_const 6
  have hfin : ∫⁻ y, g y < ⊤ := by
    have h6 : Integrable (fun y => ‖X y‖ ^ 6) :=
      (show MemLp X ((6 : ℕ) : ENNReal) volume by exact_mod_cast hv).integrable_norm_pow (by norm_num)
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
      ‖∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2))‖ₑ ≤
        ENNReal.ofReal (2 * π) * ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ +
          ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
    intro p hp
    have hr : 0 < p.1 := hp.1.1
    have hc : ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ = ENNReal.ofReal (p.1 ^ (-(1 / 5 : ℝ))) :=
      eNorm_eq_ofReal (Real.rpow_nonneg hr.le _)
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ θ in Ioo (-π) π, ‖φ θ (X (cylPoint p.1 θ p.2))‖ₑ
        ≤ ∫⁻ θ in Ioo (-π) π, (ENNReal.ofReal (p.1 ^ (-(1 / 5 : ℝ))) +
            ENNReal.ofReal p.1 * g (cylPoint p.1 θ p.2)) :=
          lintegral_mono fun θ => pt_bound_gen p.1 hr φ hφb θ _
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
  calc ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z, ‖∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2))‖ₑ
      ≤ ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z, (ENNReal.ofReal (2 * π) * ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ +
          ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) := setLIntegral_mono' hS hpt
    _ = ENNReal.ofReal (2 * π) * (∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z, ‖p.1 ^ (-(1 / 5 : ℝ))‖ₑ) +
          ∫⁻ p in Ioc (0 : ℝ) R ×ˢ Icc (-Z) Z,
            ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
        rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA, hB⟩

theorem op_six {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hs : IsSecondOrderField m v G H)
    {χ : Space → ℝ} (hχ : IsTestScalar χ) (hχ1 : ∀ y, |χ y| ≤ 1) :
    MemLp (fun y => χ y • G y) 6 volume := by
  have hcol := fun b => SteadyCert.col_six hs hχ hχ1 b
  have hsum : MemLp (fun y => ∑ b : Fin 3, ‖χ y • G y (unitVector b)‖) 6 volume :=
    memLp_finsetSum _ fun b _ => (hcol b).norm
  refine (hsum.of_le_mul (c := 3) (hχ.1.continuous.aestronglyMeasurable.smul hs.measurable_gradient)
    (Filter.Eventually.of_forall fun y => ?_))
  have h := Breakdown.Freq.Internal.GradSixDecay.opNorm_le_three_mul (χ y • G y)
  have hs2 : Real.sqrt (∑ i : Fin 3, ‖(χ y • G y) (unitVector i)‖ ^ 2) ≤
      ∑ b : Fin 3, ‖χ y • G y (unitVector b)‖ := by
    rw [Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    simp only [FunLike.coe_smul, Pi.smul_apply]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  nlinarith

end Breakdown.FracInternal.ModeRectIntegrable

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis
open Set Real
open Breakdown.FracInternal.ModeRectIntegrable Breakdown.FracInternal.ModeHeightAxis
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal

theorem modeRectIntegrable : ModeRectIntegrableStatement := by
  intro k N c K S B L hL x hx n a b
  have hs := hx.1
  rw [← hL.order_eq] at hs
  have hK := hL.box_valid
  have hsub := CellAnalysis.rect_sub K hK
  have hKm : MeasurableSet K.rect := measurableSet_Icc.prod measurableSet_Icc
  constructor
  · have hint0 : IntegrableOn _ (Icc 0 K.r₂ ×ˢ Icc (-K.z₂) K.z₂) :=
      (six_int K.r₂ K.z₂ hs.velocity_six (velKernel L.order n a) (velKernel_cont L.order n a)
        (velKernel_bound L.order n a)).const_mul (1 / (2 * π) : ℂ)
    have hint := hint0.mono_set hsub
    refine IntegrableOn.congr_fun hint (fun p _ => ?_) hKm
    simp only [CellLayout.velMode]
    rw [modeVec_eq]
  · set ρ : ℝ := 2 * |K.r₂| + |K.z₂| + 1 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hχ : IsTestScalar (radialCutoff ρ) := ⟨contDiff_radialCutoff hρ0, hasCompactSupport_radialCutoff hρ0⟩
    have hχ1 : ∀ y, |radialCutoff ρ y| ≤ 1 := fun y => by
      rw [abs_of_nonneg (radialCutoff_nonneg ρ y)]
      exact radialCutoff_le_one ρ y
    have h6 := op_six hs hχ hχ1
    have hint0 : IntegrableOn _ (Icc 0 K.r₂ ×ˢ Icc (-K.z₂) K.z₂) :=
      (six_int K.r₂ K.z₂ h6 (gradKernel L.order n a b) (gradKernel_cont L.order n a b)
        (gradKernel_bound L.order n a b)).const_mul (1 / (2 * π) : ℂ)
    have hint := hint0.mono_set hsub
    refine IntegrableOn.congr_fun hint (fun p hp => ?_) hKm
    simp only [CellLayout.gradModeOf]
    rw [gradMode_eq]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
    have hp' := hsub hp
    have hn : ‖cylPoint p.1 θ p.2‖ ≤ ρ := by
      refine (CellAnalysis.cyl_norm _ _ _).trans ?_
      have h1 : |p.1| ≤ |K.r₂| := by rw [abs_of_nonneg hp'.1.1]; exact hp'.1.2.trans (le_abs_self _)
      have h2 : |p.2| ≤ |K.z₂| :=
        abs_le.2 ⟨by linarith [hp'.2.1, le_abs_self K.z₂, neg_abs_le K.z₂], hp'.2.2.trans (le_abs_self _)⟩
      rw [hρ]
      linarith
    simp only [radialCutoff_eq_one hρ0 hn, one_smul]

end Breakdown.CellCert.CellFormula
