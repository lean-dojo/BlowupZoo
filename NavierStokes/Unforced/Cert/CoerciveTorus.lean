/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveNodes
public import PDE.Analysis.Fourier.Series

/-!
# Parseval's identity for double Fourier series on `[0, 1] × [0, 2π]`

For a measurable real `g(τ, φ)` on `[0, 1] × [0, 2π]` with finite integral of `g²`, the squared
Fourier modes `modeAverage (n, m)` of `g` sum over `ℤ × ℤ` to `1/(2π)` times the integral of `g²`.
This is `TorusSquareSumHolds`, and `Breakdown.Coercive.torusSquareSumHolds_proof` proves it with
Parseval's identity in one variable, in `τ` for each `m` and then in `φ` for almost every `τ`. Seven
modules use it for sums over modes, among them `NavierStokes.Unforced.Cert.CoerciveMain` and
`NavierStokes.Unforced.CertCell.MeanStretchModeSum`.

## Motivation

The modes of the coercive estimate are Fourier coefficients in the time and in the angle of
rotation. Every sum over modes in the proof goes back to Parseval's identity on the torus of
these two variables. This module proves it, the proposition `TorusSquareSumHolds`. It serves
the coercive estimate of a certificate (question `unforced`), in the chains coercive and cell.

## The idea

For a real function `g(τ, φ)` the mode `(n, m)` is
`(1/2π) ∫₀¹ ∫₀^{2π} e^{-i(2πnτ + mφ)} g dφ dτ`. It is the `n`-th Fourier coefficient on
`[0, 1]` of the function `τ ↦ c_m(τ)`, where `c_m(τ)` is the `m`-th Fourier coefficient of
`g(τ, ·)` on `[0, 2π]`. Apply the one-dimensional identity of Mathlib in `τ` for each `m`,
exchange the sum over `m` with the integral over `τ`, and apply it in `φ` for almost every
`τ`.

## Main results

* **general lemma** `Breakdown.Coercive.torusSquareSumHolds_proof`: the proposition
  `TorusSquareSumHolds`. For a measurable real `g` on `[0, 1] × [0, 2π]` with finite integral
  of `g²`, the sum over `ι ∈ ℤ × ℤ` of the squares of the modes `modeAverage ι` of `g` is
  `1/(2π)` times the integral of `g²`.
* **definition** `Breakdown.Coercive.TorusInternal.sliceCoeff`, with the lemma
  `Breakdown.Coercive.TorusInternal.modeAverage_eq`: the `m`-th Fourier coefficient in `φ` at
  a fixed `τ`; the mode `(n, m)` is the `n`-th Fourier coefficient in `τ` of that function.

## Relations

The proposition `Breakdown.Coercive.TorusSquareSumHolds` is stated in
`NavierStokes.Unforced.Cert.CoerciveNodes`. The proof is used by
`Breakdown.Coercive.modeSquareSumHolds_proved` and
`Breakdown.Coercive.stretchMeanBoundHolds_proof` of `NavierStokes.Unforced.Cert.CoerciveMain`,
by `NavierStokes.Unforced.Cert.ExtendedCoerciveMain`, and by modules of the cell layer, among
them `NavierStokes.Unforced.CertCell.MeanStretchModeSum` and
`NavierStokes.Unforced.CertCell.FormNegativeSquareSum`.

The module uses the shared lemmas `PDE.Analysis.tsum_ofReal_sq_norm_fourierCoeffOn` of
`PDE.Analysis.Fourier.Series`.

## What stays open

Nothing: the identity is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace Coercive

namespace TorusInternal

def sliceCoeff (g : ℝ → ℝ → ℝ) (m : ℤ) (τ : ℝ) : ℂ :=
  AddCircle.fourierCoeffOn Real.two_pi_pos (fun φ => (g τ φ : ℂ)) m

theorem modeAverage_eq (g : ℝ → ℝ → ℝ) (n m : ℤ) :
    modeAverage (n, m) (fun τ φ (_ : Unit) => g τ φ) () =
      AddCircle.fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (sliceCoeff g m) n := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hexp : ∀ τ φ : ℝ,
      Complex.exp (-(((2 * Real.pi * (n : ℝ) * τ + (m : ℝ) * φ : ℝ) : ℂ) * Complex.I)) =
        AddCircle.fourier (-n) (τ : AddCircle ((1 : ℝ) - 0)) *
          AddCircle.fourier (-m) (φ : AddCircle (2 * Real.pi - 0)) := by
    intro τ φ
    rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  simp only [modeAverage, sliceCoeff, fourierCoeffOn_eq_integral, hexp, smul_eq_mul,
    Complex.real_smul]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  push_cast
  ring

end TorusInternal

open TorusInternal

/-- For a measurable real `g` on `[0, 1] × [0, 2π]` with `∫ g²` finite, the squares of the modes
`modeAverage ι` of `g` sum to `1/(2π)` times `∫ g²`. The sum is over `ι ∈ ℤ × ℤ`. This is the
proposition `TorusSquareSumHolds`. -/
theorem torusSquareSumHolds_proof : TorusSquareSumHolds := by
  intro g hg hfin
  have hg2 : AEStronglyMeasurable (fun z : ℝ × ℝ => g z.1 z.2 ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) (2 * Real.pi)))) :=
    hg.pow 2
  have hI : Integrable (fun z : ℝ × ℝ => g z.1 z.2 ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) (2 * Real.pi)))) := by
    refine ⟨hg2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => sq_nonneg _),
      lintegral_prod _ hg2.aemeasurable.ennreal_ofReal]
    exact hfin
  have hsec : ∀ᵐ τ ∂(volume.restrict (Icc (0 : ℝ) 1)),
      MemLp (fun φ => (g τ φ : ℂ)) 2 (volume.restrict (Icc (0 : ℝ) (2 * Real.pi))) := by
    filter_upwards [hg.prodMk_left, hI.prod_right_ae] with τ hm hi
    have hm' : AEStronglyMeasurable (fun φ => (g τ φ : ℂ))
        (volume.restrict (Icc (0 : ℝ) (2 * Real.pi))) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hm
    refine (memLp_two_iff_integrable_sq_norm hm').2 ?_
    simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hi
  have hres2 : volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)) =
      volume.restrict (Icc (0 : ℝ) (2 * Real.pi)) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have ha_meas : ∀ m : ℤ, AEStronglyMeasurable (sliceCoeff g m) (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro m
    have heq : sliceCoeff g m = fun τ => (1 / (2 * Real.pi - 0)) •
        ∫ φ, AddCircle.fourier (-m) (φ : AddCircle (2 * Real.pi - 0)) • (g τ φ : ℂ)
          ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))) := by
      funext τ
      rw [sliceCoeff, fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        hres2]
    rw [heq]
    refine AEStronglyMeasurable.const_smul ?_ (1 / (2 * Real.pi - 0) : ℝ)
    have hc : Continuous (fun z : ℝ × ℝ => AddCircle.fourier (-m) (z.2 : AddCircle (2 * Real.pi - 0))) := by
      simp only [fourier_coe_apply]
      fun_prop
    have hF : AEStronglyMeasurable
        (fun z : ℝ × ℝ => AddCircle.fourier (-m) (z.2 : AddCircle (2 * Real.pi - 0)) • (g z.1 z.2 : ℂ))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) (2 * Real.pi)))) :=
      hc.aestronglyMeasurable.smul (Complex.continuous_ofReal.comp_aestronglyMeasurable hg)
    exact hF.integral_prod_right'
  have hB : Integrable (fun τ => (2 * Real.pi - 0)⁻¹ *
      ∫ φ, g τ φ ^ 2 ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))))
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    hI.integral_prod_left.const_mul _
  have ha_L2 : ∀ m : ℤ, MemLp (sliceCoeff g m) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro m
    refine (memLp_two_iff_integrable_sq_norm (ha_meas m)).2
      (hB.mono' ((ha_meas m).norm.pow 2) ?_)
    filter_upwards [hsec] with τ hτ
    have hτ' : MemLp (fun φ => (g τ φ : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
      rw [hres2]; exact hτ
    have hs := hasSum_sq_fourierCoeffOn Real.two_pi_pos hτ'
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, hres2, smul_eq_mul] at hs
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hs
    rw [Real.norm_of_nonneg (by positivity)]
    exact le_hasSum hs m (fun j _ => by positivity)
  have hmode : ∀ ι : ℤ × ℤ, modeAverage ι (fun τ φ (_ : Unit) => g τ φ) () =
      AddCircle.fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (sliceCoeff g ι.2) ι.1 :=
    fun ι => modeAverage_eq g ι.1 ι.2
  simp_rw [hmode]
  rw [tsum_prod', tsum_comm]
  calc ∑' m : ℤ, ∑' n : ℤ,
        ENNReal.ofReal (‖AddCircle.fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (sliceCoeff g m) n‖ ^ 2)
      = ∑' m : ℤ, ∫⁻ τ in Icc (0 : ℝ) 1, ENNReal.ofReal (‖sliceCoeff g m τ‖ ^ 2) := by
        refine tsum_congr fun m => ?_
        rw [tsum_ofReal_sq_norm_fourierCoeffOn _ (ha_L2 m)]
        simp
    _ = ∫⁻ τ in Icc (0 : ℝ) 1, ∑' m : ℤ, ENNReal.ofReal (‖sliceCoeff g m τ‖ ^ 2) :=
        (lintegral_tsum fun m => ((ha_meas m).norm.pow 2).aemeasurable.ennreal_ofReal).symm
    _ = ∫⁻ τ in Icc (0 : ℝ) 1, ENNReal.ofReal ((2 * Real.pi - 0)⁻¹) *
          ∫⁻ φ in Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (‖(g τ φ : ℂ)‖ ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hsec] with τ hτ
        exact tsum_ofReal_sq_norm_fourierCoeffOn Real.two_pi_pos hτ
    _ = ENNReal.ofReal (1 / (2 * Real.pi)) *
          ∫⁻ τ in Icc (0 : ℝ) 1, ∫⁻ φ in Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g τ φ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sub_zero, one_div]
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Coercive

end Breakdown
