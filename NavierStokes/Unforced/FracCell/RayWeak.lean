/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StExterior
public import NavierStokes.Unforced.Uniqueness.CutoffBounds
public import NavierStokes.Unforced.FracCert.DefsLemmas
import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# The Hardy inequality on the exterior of a star-shaped region, for fields with a weak gradient

## Motivation

The fields of the cell certificate are not smooth: the velocity is in `L⁶` and has a weak
gradient in `L²`. This module extends the Hardy inequality on the exterior region from smooth
fields with compact support to such fields. It serves the analogue with fractional dissipation,
in the bound of the exterior of the cell region (question `unforced`).

## The idea

Let `v` be in `L⁶` with weak gradient `G` and `∫ |G|²` finite. Mollification gives smooth fields
`w_n → v` almost everywhere whose gradients are the mollifications of `G`. So
`∫ |Dw_n|² ≤ ∫ |G|²` and `Dw_n → G` almost everywhere. A radial cutoff `χ_R w_n` has compact
support, and the extra term `∫ |∇χ_R|² |w_n|²` tends to zero as `R → ∞`, because `w_n` is in
`L⁶`. This gives smooth fields `u_n` with compact support such that `u_n → v` and
`|Du_n|² → |G|²` almost everywhere and `∫ |Du_n|² ≤ ∫ |G|² + 1/(n + 1)`. On the region
`S = {y : R(y) < |y|}` the inequality for smooth fields holds for each `u_n`. Fatou's lemma is
applied to `1_S |u_n|²/|y|² + 4 · 1_{Sᶜ} |Du_n|²`, whose integral is at most
`4 (∫ |G|² + 1/(n + 1))`. In the limit `∫_S |v|²/|y|² + 4 ∫_{Sᶜ} |G|² ≤ 4 ∫ |G|²`, which is the
claim.

## Main results

The module has one public theorem; its 11 other declarations are private.

* **all** `Breakdown.CellCert.Exterior.rayWeak_of`: `RaySmoothStatement` implies
  `RayWeakStatement`. That is: for a measurable `R : ℝ³ → ℝ` with `0 < R₀ ≤ R ≤ R₁` and
  `R(t y) = R(y)` for `t > 0`, and for a measurable `v : ℝ³ → ℝ³` in `L⁶` with a measurable weak
  gradient `G` such that `entrySq G` is integrable, the function `|v|²/|y|²` is integrable on
  `{y : R(y) < |y|}` and `∫_{R(y) < |y|} |v|²/|y|² ≤ 4 ∫_{R(y) < |y|} entrySq G`.

The private declarations are the steps of the approximation: the support of the gradient of
the radial cutoff, the decay of the cutoff term, the energy of a cut off field, a Jensen
inequality for a mollification, the gradient of a mollification, and the two approximating
sequences.

## Relations

Uses `Breakdown.CellCert.Exterior.RaySmoothStatement` and
`Breakdown.CellCert.Exterior.RayWeakStatement` of `NavierStokes.Unforced.FracCell.StExterior`,
and the radial cutoff `Breakdown.radialCutoff` with its bounds from
`NavierStokes.Unforced.Uniqueness.CutoffBounds`. `NavierStokes.Unforced.FracCell.FinalChain`
passes `Breakdown.CellCert.Exterior.rayWeak_of` to `Breakdown.CellCert.Exterior.exteriorNonneg_of`,
which shows that the integral of the density of the quadratic form over the complement of the
cell region is nonnegative.

## What stays open

The inequality for smooth fields is a hypothesis here; it is proved in
`NavierStokes.Unforced.FracCell.RaySmooth`. The result needs `v` in `L⁶`; this is used for the
cutoff at large radius.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal NNReal
open MeasureTheory Filter Topology
open scoped Convolution

noncomputable section

namespace Breakdown

namespace FracInternal

namespace RayWeakApprox

open SteadyCert

private theorem entrySq_cutoff_le {w : Space → Space} (hw : ContDiff ℝ ∞ w) {R : ℝ} (hR : 0 < R) {θ : ℝ}
    (hθ : 0 < θ) (y : Space) :
    entrySq (fderiv ℝ (fun z => radialCutoff R z • w z) y) ≤
      (1 + θ) * entrySq (fderiv ℝ w y) +
        3 * (1 + θ⁻¹) * (‖fderiv ℝ (radialCutoff R) y‖ ^ 2 * ‖w y‖ ^ 2) := by
  have hcd : DifferentiableAt ℝ (radialCutoff R) y :=
    ((contDiff_radialCutoff hR).differentiable (by simp)) y
  have hwd : DifferentiableAt ℝ w y := (hw.differentiable (by simp)) y
  rw [show (fun z => radialCutoff R z • w z) = radialCutoff R • w from rfl, fderiv_smul hcd hwd]
  simp only [entrySq]
  have key : ∀ i : Fin 3, ‖(radialCutoff R y • fderiv ℝ w y +
      (fderiv ℝ (radialCutoff R) y).smulRight (w y)) (unitVector i)‖ ^ 2 ≤
      (1 + θ) * ‖fderiv ℝ w y (unitVector i)‖ ^ 2 +
        (1 + θ⁻¹) * (‖fderiv ℝ (radialCutoff R) y‖ ^ 2 * ‖w y‖ ^ 2) := by
    intro i
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have h0 := radialCutoff_nonneg R y
    have h1 := radialCutoff_le_one R y
    have hu : ‖unitVector i‖ = 1 := by simp [unitVector]
    have ha : ‖radialCutoff R y • fderiv ℝ w y (unitVector i)‖ ≤ ‖fderiv ℝ w y (unitVector i)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    have hb : ‖fderiv ℝ (radialCutoff R) y (unitVector i) • w y‖ ≤
        ‖fderiv ℝ (radialCutoff R) y‖ * ‖w y‖ := by
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa [hu] using (fderiv ℝ (radialCutoff R) y).le_opNorm (unitVector i)
    have ht := norm_add_le (radialCutoff R y • fderiv ℝ w y (unitVector i))
      (fderiv ℝ (radialCutoff R) y (unitVector i) • w y)
    have hs : ‖radialCutoff R y • fderiv ℝ w y (unitVector i) +
        fderiv ℝ (radialCutoff R) y (unitVector i) • w y‖ ^ 2 ≤
        (‖fderiv ℝ w y (unitVector i)‖ + ‖fderiv ℝ (radialCutoff R) y‖ * ‖w y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (ht.trans (add_le_add ha hb)) 2
    refine hs.trans ((add_sq_le_one_add_mul_sq hθ).trans_eq ?_)
    ring
  refine (Finset.sum_le_sum fun i _ => key i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

private theorem cutoffEnergy (w : Space → Space) (hw : ContDiff ℝ ∞ w) (h6 : MemLp w 6 volume)
    (hE : Integrable (fun y => entrySq (fderiv ℝ w y))) (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, R₀ ≤ R →
      ∫ y, entrySq (fderiv ℝ (fun z => radialCutoff R z • w z) y) ≤ (∫ y, entrySq (fderiv ℝ w y)) + η := by
  set B := ∫ y, entrySq (fderiv ℝ w y) with hB
  have hB0 : 0 ≤ B := integral_nonneg fun y => Finset.sum_nonneg fun _ _ => by positivity
  set θ := η / (2 * (B + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθB : θ * B ≤ η / 2 := by
    rw [hθ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ht := cutoffTail w hw.continuous h6
  have hev : ∀ᶠ R in atTop, 3 * (1 + θ⁻¹) * ∫ y, ‖fderiv ℝ (radialCutoff R) y‖ ^ 2 * ‖w y‖ ^ 2 < η / 2 := by
    have := (ht.const_mul (3 * (1 + θ⁻¹)))
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hev
  refine ⟨max R₁ 1, by positivity, fun R hR => ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hcc : ContDiff ℝ ∞ (radialCutoff R) := contDiff_radialCutoff hRpos
  have hT : Integrable (fun y => ‖fderiv ℝ (radialCutoff R) y‖ ^ 2 * ‖w y‖ ^ 2) := by
    refine Continuous.integrable_of_hasCompactSupport
      (((hcc.continuous_fderiv (by simp)).norm.pow 2).mul (hw.continuous.norm.pow 2)) ?_
    exact ((hasCompactSupport_radialCutoff hRpos).fderiv (𝕜 := ℝ)).mono fun y hy h0 => hy (by simp [h0])
  have hpc : ContDiff ℝ ∞ (fun z => radialCutoff R z • w z) := hcc.smul hw
  have hps : HasCompactSupport (fun z => radialCutoff R z • w z) :=
    (hasCompactSupport_radialCutoff hRpos).smul_right
  have hL : Integrable (fun y => entrySq (fderiv ℝ (fun z => radialCutoff R z • w z) y)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · simp only [entrySq]
      exact continuous_finsetSum _ fun i _ =>
        (((hpc.continuous_fderiv (by simp)).clm_apply continuous_const).norm).pow 2
    · exact (hps.fderiv (𝕜 := ℝ)).mono fun y hy h0 => hy (by simp [entrySq, h0])
  have hmono : ∫ y, entrySq (fderiv ℝ (fun z => radialCutoff R z • w z) y) ≤
      ∫ y, ((1 + θ) * entrySq (fderiv ℝ w y) +
        3 * (1 + θ⁻¹) * (‖fderiv ℝ (radialCutoff R) y‖ ^ 2 * ‖w y‖ ^ 2)) := integral_mono hL ((hE.const_mul (1 + θ)).add (hT.const_mul (3 * (1 + θ⁻¹))))
    (fun y => entrySq_cutoff_le hw hRpos hθ0 y)
  rw [integral_add (hE.const_mul (1 + θ)) (hT.const_mul (3 * (1 + θ⁻¹))), integral_const_mul,
    integral_const_mul] at hmono
  have h2 := hR₁ R (le_trans (le_max_left _ _) hR)
  have : (1 + θ) * B = B + θ * B := by ring
  linarith



private theorem smoothApprox (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (h6 : MemLp v 6 volume) (hG : Integrable (fun y => entrySq (G y)))
    (hGm : ∀ j : Fin 3, AEStronglyMeasurable (fun y => G y (unitVector j)) volume)
    (hw : IsWeakGradientOf v G) :
    ∃ w : ℕ → Space → Space, (∀ n, ContDiff ℝ ∞ (w n)) ∧ (∀ n, MemLp (w n) 6 volume) ∧
      (∀ n, Integrable (fun y => entrySq (fderiv ℝ (w n) y))) ∧
      (∀ n, ∫ y, entrySq (fderiv ℝ (w n) y) ≤ ∫ y, entrySq (G y)) ∧
      (∀ᵐ y ∂volume, Tendsto (fun n => w n y) atTop (𝓝 (v y))) ∧
      ∀ j : Fin 3, ∀ᵐ y ∂volume,
        Tendsto (fun n => fderiv ℝ (w n) y (unitVector j)) atTop (𝓝 (G y (unitVector j))) := by
  have hloc : LocallyIntegrable v volume := h6.locallyIntegrable (by norm_num)
  have hGc : ∀ j : Fin 3, Integrable (fun z => ‖G z (unitVector j)‖ ^ 2) := fun j =>
    hG.mono' ((hGm j).norm.pow 2) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [entrySq]
      exact Finset.single_le_sum (f := fun i => ‖G z (unitVector i)‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j))
  have h6' : MemLp v ((6 : ℕ) : ℝ≥0∞) volume := by exact_mod_cast h6
  have hI6 : Integrable (fun z => ‖v z‖ ^ 6) := h6'.integrable_norm_pow (by norm_num)
  let φ : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) this]
      linarith⟩
  have hρi : ∀ n, Integrable ((φ n).normed volume) := fun n => (φ n).integrable_normed
  have hwc : ∀ n, ContDiff ℝ ∞ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) :=
    fun n => ((φ n).hasCompactSupport_normed).contDiff_convolution_left _ (φ n).contDiff_normed hloc
  have hEpt : ∀ n y, entrySq (fderiv ℝ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) y) ≤
      ∑ j : Fin 3, ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun z => ‖G z (unitVector j)‖ ^ 2) y := by
    intro n y
    simp only [entrySq, SteadyCert.conv_fderiv_apply (φ n) v G h6 hw y]
    exact Finset.sum_le_sum fun j _ =>
      normPow_convolution_le (φ n) _ 2 (by norm_num) (hGc j) y
  have hSi : ∀ n, Integrable (fun y => ∑ j : Fin 3, ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      fun z => ‖G z (unitVector j)‖ ^ 2) y) := fun n =>
    integrable_finsetSum _ fun j _ => (hρi n).integrable_convolution _ (hGc j)
  have hEc : ∀ n, Continuous (fun y =>
      entrySq (fderiv ℝ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) y)) := by
    intro n
    simp only [entrySq]
    exact continuous_finsetSum _ fun i _ =>
      ((((hwc n).continuous_fderiv (by simp)).clm_apply continuous_const).norm).pow 2
  have hEi : ∀ n, Integrable (fun y =>
      entrySq (fderiv ℝ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) y)) := fun n =>
    (hSi n).mono' (hEc n).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
      exact hEpt n y)
  have hφr : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hφK : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn := by
    refine Eventually.of_forall fun n => le_of_eq ?_
    show 1 / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1)))
    field_simp
  refine ⟨fun n => (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v, hwc, fun n => ?_,
    hEi, fun n => ?_, ?_, fun j => ?_⟩
  · have hm : AEStronglyMeasurable ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) volume :=
      (hwc n).continuous.aestronglyMeasurable
    have hi : Integrable (fun y => ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) y‖ ^ 6) :=
      ((hρi n).integrable_convolution _ hI6).mono' (hm.norm.pow 6) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact normPow_convolution_le (φ n) v 6 (by norm_num) hI6 y)
    refine (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).1 ?_
    simpa using hi
  · refine (integral_mono (hEi n) (hSi n) (hEpt n)).trans_eq ?_
    rw [integral_finsetSum _ fun j _ => (hρi n).integrable_convolution _ (hGc j)]
    simp only [entrySq]
    rw [integral_finsetSum _ fun j _ => hGc j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hρi n) (hGc j)]
    simp [ContDiffBump.integral_normed]
  · exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) (K := 2) hφr hφK hloc
  · have hlocG : LocallyIntegrable (fun z => G z (unitVector j)) volume :=
      ((memLp_two_iff_integrable_sq_norm (hGm j)).2 (hGc j)).locallyIntegrable (by norm_num)
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) (K := 2) hφr hφK
      hlocG] with y hy
    exact hy.congr fun n => (SteadyCert.conv_fderiv_apply (φ n) v G h6 hw y j).symm



private theorem approxSeq (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (h6 : MemLp v 6 volume) (hG : Integrable (fun y => entrySq (G y)))
    (hGm : ∀ j : Fin 3, AEStronglyMeasurable (fun y => G y (unitVector j)) volume)
    (hw : IsWeakGradientOf v G) :
    ∃ u : ℕ → Space → Space, (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n)) ∧
      (∀ᵐ y ∂volume, Tendsto (fun n => u n y) atTop (𝓝 (v y))) ∧
      (∀ᵐ y ∂volume, Tendsto (fun n => entrySq (fderiv ℝ (u n) y)) atTop (𝓝 (entrySq (G y)))) ∧
      ∀ n, ∫ y, entrySq (fderiv ℝ (u n) y) ≤ (∫ y, entrySq (G y)) + 1 / ((n : ℝ) + 1) := by
  obtain ⟨w, hwc, hw6, hwE, hwle, hwlim, hwd⟩ := smoothApprox v G h6 hG hGm hw
  have hcut := fun n => cutoffEnergy (w n) (hwc n) (hw6 n) (hwE n) (1 / ((n : ℝ) + 1)) (by positivity)
  choose R₀ hR₀ hR₀le using hcut
  set R : ℕ → ℝ := fun n => max (R₀ n) ((n : ℝ) + 1) with hR
  have hRpos : ∀ n, 0 < R n := fun n => lt_of_lt_of_le (hR₀ n) (le_max_left _ _)
  refine ⟨fun n z => radialCutoff (R n) z • w n z, fun n => ⟨?_, ?_⟩, ?_, ?_, fun n => ?_⟩
  · exact (contDiff_radialCutoff (hRpos n)).smul (hwc n)
  · exact (hasCompactSupport_radialCutoff (hRpos n)).smul_right
  · filter_upwards [hwlim] with y hy
    refine hy.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : ‖y‖ ≤ R n := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      exact le_trans hN (le_trans (by linarith) (le_max_right _ _))
    simp [radialCutoff_eq_one (hRpos n) h1]
  · have hall : ∀ᵐ y ∂volume, ∀ j : Fin 3,
        Tendsto (fun n => fderiv ℝ (w n) y (unitVector j)) atTop (𝓝 (G y (unitVector j))) :=
      ae_all_iff.2 hwd
    filter_upwards [hall] with y hy
    have hev : ∀ᶠ n in atTop, fderiv ℝ (fun z => radialCutoff (R n) z • w n z) y = fderiv ℝ (w n) y := by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : ‖y‖ < R n := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        exact lt_of_lt_of_le hN (le_trans (by linarith) (le_max_right _ _))
      have he : (fun z => radialCutoff (R n) z • w n z) =ᶠ[𝓝 y] w n := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show y ∈ Metric.ball (0 : Space) (R n) by simpa using h1)]
          with z hz
        rw [radialCutoff_eq_one (hRpos n) (le_of_lt (by simpa using hz)), one_smul]
      exact he.fderiv_eq
    have hlim : Tendsto (fun n => entrySq (fderiv ℝ (w n) y)) atTop (𝓝 (entrySq (G y))) := by
      simp only [entrySq]
      exact tendsto_finsetSum _ fun i _ => ((hy i).norm).pow 2
    refine hlim.congr' ?_
    filter_upwards [hev] with n hn
    rw [hn]
  · exact (hR₀le n (R n) (le_max_left _ _)).trans (add_le_add (hwle n) le_rfl)

end RayWeakApprox

end FracInternal

namespace CellCert

namespace Exterior

open SteadyCert

theorem rayWeak_of (h1 : RaySmoothStatement) : RayWeakStatement := by
  intro R R₀ R₁ hRm hR₀ hRb hRh v G hv h6 hGm hG hw
  have hGc : ∀ j : Fin 3, AEStronglyMeasurable (fun y => G y (unitVector j)) volume := fun j =>
    (ContinuousLinearMap.apply ℝ Space (unitVector j)).continuous.comp_aestronglyMeasurable hGm
  obtain ⟨u, hu, hlim, hElim, hE⟩ := FracInternal.RayWeakApprox.approxSeq v G h6 hG hGc hw
  have hS : MeasurableSet (rayRegion R) := measurableSet_lt hRm measurable_norm
  set S := rayRegion R with hSdef
  set A := ∫ y, entrySq (G y) with hA
  have hA0 : 0 ≤ A := integral_nonneg fun y => SteadyCert.entrySq_nonneg _
  set d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hd
  have hdlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set F : ℕ → Space → ℝ := fun n y => S.indicator (fun z => ‖u n z‖ ^ 2 / ‖z‖ ^ 2) y +
    4 * Sᶜ.indicator (fun z => entrySq (fderiv ℝ (u n) z)) y with hF
  set Fl : Space → ℝ := fun y => S.indicator (fun z => ‖v z‖ ^ 2 / ‖z‖ ^ 2) y +
    4 * Sᶜ.indicator (fun z => entrySq (G z)) y with hFl
  have hEi : ∀ n, Integrable (fun y => entrySq (fderiv ℝ (u n) y)) := by
    intro n
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · simp only [entrySq]
      exact continuous_finsetSum _ fun i _ =>
        ((((hu n).1.continuous_fderiv (by simp)).clm_apply continuous_const).norm).pow 2
    · exact ((hu n).2.fderiv (𝕜 := ℝ)).mono fun y hy h0 => hy (by simp [entrySq, h0])
  have hfS : ∀ n, IntegrableOn (fun z => ‖u n z‖ ^ 2 / ‖z‖ ^ 2) S := by
    intro n
    have hb : Integrable (fun z => ‖u n z‖ ^ 2 / R₀ ^ 2) :=
      (((hu n).1.continuous.norm.pow 2).div_const _).integrable_of_hasCompactSupport
        ((hu n).2.mono fun z hz h0 => hz (by simp [h0]))
    refine hb.integrableOn.mono' ?_ ?_
    · exact ((((hu n).1.continuous.norm.pow 2).measurable.div
        (continuous_norm.pow 2).measurable).aestronglyMeasurable)
    · refine (ae_restrict_iff' hS).2 (ae_of_all _ fun z hz => ?_)
      have hlt : R₀ < ‖z‖ := lt_of_le_of_lt (hRb z).1 hz
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hR₀.le hlt.le 2)
  have hFi : ∀ n, Integrable (F n) := fun n =>
    ((integrable_indicator_iff hS).2 (hfS n)).add (((hEi n).indicator hS.compl).const_mul 4)
  have hFn : ∀ n y, 0 ≤ F n y := fun n y =>
    add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
      (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun z _ => SteadyCert.entrySq_nonneg _) _))
  have hbound : ∀ n, ∫ y, F n y ≤ 4 * (A + d n) := by
    intro n
    have e1 : ∫ y, F n y = (∫ y in S, ‖u n y‖ ^ 2 / ‖y‖ ^ 2) + 4 * ∫ y in Sᶜ, entrySq (fderiv ℝ (u n) y) := by
      simp only [hF]
      rw [integral_add ((integrable_indicator_iff hS).2 (hfS n)) (((hEi n).indicator hS.compl).const_mul 4),
        integral_const_mul, integral_indicator hS, integral_indicator hS.compl]
    have e2 := integral_add_compl hS (hEi n)
    have e3 := h1 R R₀ R₁ hRm hR₀ hRb hRh (u n) (hu n).1 (hu n).2
    have e4 : ∫ y, entrySq (fderiv ℝ (u n) y) ≤ A + d n := by simpa only [hA, hd] using hE n
    rw [e1]
    linarith
  have hpt : ∀ᵐ y ∂volume, Tendsto (fun n => F n y) atTop (𝓝 (Fl y)) := by
    filter_upwards [hlim, hElim] with y hy hyE
    by_cases hyS : y ∈ S
    · have hc : y ∉ Sᶜ := Set.notMem_compl_iff.2 hyS
      simp only [hF, hFl, Set.indicator_of_mem hyS, Set.indicator_of_notMem hc, mul_zero, add_zero]
      exact ((hy.norm).pow 2).div_const _
    · have hc : y ∈ Sᶜ := hyS
      simp only [hF, hFl, Set.indicator_of_mem hc, Set.indicator_of_notMem hyS, zero_add]
      exact hyE.const_mul 4
  have hvm : AEStronglyMeasurable (fun y => ‖v y‖ ^ 2 / ‖y‖ ^ 2) volume :=
    (hv.norm.pow 2).mul ((continuous_norm.pow 2).measurable.inv.aestronglyMeasurable)
  have hFlm : AEStronglyMeasurable Fl volume :=
    (hvm.indicator hS).add ((hG.1.indicator hS.compl).const_mul 4)
  have hFl0 : ∀ y, 0 ≤ Fl y := fun y =>
    add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
      (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun z _ => SteadyCert.entrySq_nonneg _) _))
  have hlimB : Tendsto (fun n => 4 * (A + d n)) atTop (𝓝 (4 * A)) := by
    have := (tendsto_const_nhds (x := A)).add hdlim
    rw [add_zero] at this
    exact this.const_mul 4
  have hfat : ∫⁻ y, ENNReal.ofReal (Fl y) ≤ ENNReal.ofReal (4 * A) := by
    calc ∫⁻ y, ENNReal.ofReal (Fl y)
        = ∫⁻ y, liminf (fun n => ENNReal.ofReal (F n y)) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hpt] with y hy
          exact ((ENNReal.tendsto_ofReal hy).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (F n y)) atTop :=
          lintegral_liminf_le' fun n => (hFi n).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (4 * (A + d n))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (ae_of_all _ (hFn n))]
          exact ENNReal.ofReal_le_ofReal (hbound n)
      _ = ENNReal.ofReal (4 * A) := (ENNReal.tendsto_ofReal hlimB).liminf_eq
  have hg0 : 0 ≤ᵐ[volume] Fl := ae_of_all _ hFl0
  have hint : Integrable Fl :=
    ⟨hFlm, (hasFiniteIntegral_iff_ofReal hg0).2 (lt_of_le_of_lt hfat ENNReal.ofReal_lt_top)⟩
  have hFlle : ∫ y, Fl y ≤ 4 * A := by
    rw [integral_eq_lintegral_of_nonneg_ae hg0 hFlm]
    calc (∫⁻ y, ENNReal.ofReal (Fl y)).toReal ≤ (ENNReal.ofReal (4 * A)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hfat
      _ = 4 * A := ENNReal.toReal_ofReal (by positivity)
  have hind : Integrable (S.indicator (fun z => ‖v z‖ ^ 2 / ‖z‖ ^ 2)) := by
    refine hint.mono' (hvm.indicator hS) (ae_of_all _ fun y => ?_)
    have h0 : 0 ≤ S.indicator (fun z => ‖v z‖ ^ 2 / ‖z‖ ^ 2) y :=
      Set.indicator_nonneg (fun _ _ => by positivity) _
    have h2 : 0 ≤ 4 * Sᶜ.indicator (fun z => entrySq (G z)) y :=
      mul_nonneg (by norm_num) (Set.indicator_nonneg (fun z _ => SteadyCert.entrySq_nonneg _) _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    simp only [hFl]
    linarith
  have hon : IntegrableOn (fun y => ‖v y‖ ^ 2 / ‖y‖ ^ 2) S := (integrable_indicator_iff hS).1 hind
  refine ⟨hon, ?_⟩
  have e1 : ∫ y, Fl y = (∫ y in S, ‖v y‖ ^ 2 / ‖y‖ ^ 2) + 4 * ∫ y in Sᶜ, entrySq (G y) := by
    simp only [hFl]
    rw [integral_add hind ((hG.indicator hS.compl).const_mul 4), integral_const_mul, integral_indicator hS,
      integral_indicator hS.compl]
  have e2 := integral_add_compl hS hG
  rw [e1] at hFlle
  linarith

end Exterior

end CellCert

end Breakdown
