/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ReductionLossDefs
public import NavierStokes.Unforced.Uniqueness.CutoffBounds
public import NavierStokes.Unforced.FracCert.DefsLemmas
import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# Approximation of a field in `L⁶` with weak gradient in `L²` by test fields

## Motivation

The weighted inequality for a bounded Newtonian potential is first proved for smooth fields
with compact support. To extend it, this module approximates a field in `L⁶` with a square
integrable weak gradient by such fields, in such a way that the gradient energy does not
increase in the limit. It serves the analogue with fractional dissipation, in the loss constants
of the cell certificate (question `unforced`).

## The idea

The first step is mollification. The convolution of `v` with a normalized bump function is
smooth and lies in `L⁶`. Its gradient is the mollified `G`, so its gradient energy is at most
that of `G`. As the bump shrinks, the mollified fields converge to `v` almost everywhere. The
second step is a radial cutoff `χ_R`. The gradient of `χ_R w` is `χ_R ∇w` plus a term with
`∇χ_R`, which lives in `R ≤ |y| ≤ 2R`. Since `|∇χ_R| ≤ c/R` and `w` is in `L⁶`, the integral
`∫ |∇χ_R|² |w|²` tends to zero as `R → ∞`. The inequality
`(x + y)² ≤ (1 + θ) x² + (1 + θ⁻¹) y²` then keeps the gradient energy of `χ_R w` within any
given distance of that of `w`.

## Main results

The module has one public theorem; its other 10 declarations are private.

* **general lemma** `Breakdown.FracInternal.KernelPotentialApprox.smoothCompactApprox`: let `v` be
  in `L⁶`, let `entrySq G` be integrable and the columns of `G` measurable, and let `G` be the weak
  gradient of `v`. Then there are smooth fields `u_n` with compact support such that `u_n → v`
  almost everywhere and `∫ entrySq (∇u_n) ≤ ∫ entrySq G + 1/(n + 1)` for every `n`.

## Relations

Uses the radial cutoff `Breakdown.radialCutoff` with its bounds from
`NavierStokes.Unforced.Uniqueness.CutoffBounds`, and `Breakdown.SteadyCert.IsWeakGradientOf`.
`NavierStokes.Unforced.FracCell.ReductionLossKernelPotential` uses the lemma.

## What stays open

Nothing: the lemma is proved in full generality as stated. It gives convergence almost
everywhere, not convergence in a norm.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal NNReal
open MeasureTheory Filter Topology
open scoped Convolution

noncomputable section

namespace Breakdown

namespace FracInternal

namespace KernelPotentialApprox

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



theorem smoothCompactApprox (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (h6 : MemLp v 6 volume) (hG : Integrable (fun y => entrySq (G y)))
    (hGm : ∀ j : Fin 3, AEStronglyMeasurable (fun y => G y (unitVector j)) volume)
    (hw : IsWeakGradientOf v G) :
    ∃ u : ℕ → Space → Space, (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n)) ∧
      (∀ᵐ y ∂volume, Tendsto (fun n => u n y) atTop (𝓝 (v y))) ∧
      ∀ n, ∫ y, entrySq (fderiv ℝ (u n) y) ≤ (∫ y, entrySq (G y)) + 1 / ((n : ℝ) + 1) := by
  obtain ⟨w, hwc, hw6, hwE, hwle, hwlim⟩ := SteadyCert.smoothApprox v G h6 hG hGm hw
  have hcut := fun n => cutoffEnergy (w n) (hwc n) (hw6 n) (hwE n) (1 / ((n : ℝ) + 1)) (by positivity)
  choose R₀ hR₀ hR₀le using hcut
  set R : ℕ → ℝ := fun n => max (R₀ n) ((n : ℝ) + 1) with hR
  have hRpos : ∀ n, 0 < R n := fun n => lt_of_lt_of_le (hR₀ n) (le_max_left _ _)
  refine ⟨fun n z => radialCutoff (R n) z • w n z, fun n => ⟨?_, ?_⟩, ?_, fun n => ?_⟩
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
  · exact (hR₀le n (R n) (le_max_left _ _)).trans (add_le_add (hwle n) le_rfl)
end KernelPotentialApprox

end FracInternal

end Breakdown
