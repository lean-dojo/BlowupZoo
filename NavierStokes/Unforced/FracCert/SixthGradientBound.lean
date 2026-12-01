/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.SecondOrderComplete
public import NavierStokes.Unforced.FreqTr.GradSixDecay

/-!
# The inequality of Sobolev `‖v‖_{L⁶} ≤ C ‖∇v‖_{L²}` for fields with a weak gradient

## Motivation

The velocity of a perturbation of the steady certificate is controlled only through its
gradient. Limits of perturbations need the `L⁶` norm of the velocity bounded by the `L²` norm
of the gradient, with a constant that does not depend on the field. This module proves it. It
serves the step "a certificate gives a weak rotating profile" of the analogue with fractional
dissipation (question `unforced`).

## The idea

Mathlib has the inequality for `C¹` functions with compact support. For a smooth field in
`L⁶` multiply by a cutoff at radius `R`: the extra term `|∇χ_R| |f|` is bounded in `L²` by a
constant times the `L⁶` norm of `f` outside the ball of radius `R`, which tends to zero. For a
field with a weak gradient, mollify: the mollified fields are smooth, converge almost
everywhere, and their gradients are the mollified weak gradients, whose `L²` norm is not
larger. The lemma of Fatou gives the inequality in the limit. The constant is `729 s⁶` for
the sixth power, with `s` the constant of Mathlib.

## Main results

* **general lemma** `Breakdown.SteadyCert.sixthGradientBound`: there is `C` such that every
  measurable `v : ℝ³ → ℝ³` in `L⁶` with a weak gradient `G` such that `∑ᵢ |G eᵢ|²` is integrable
  satisfies `∫ |v|⁶ ≤ C (∫ ∑ᵢ |G eᵢ|²)³` (`SixthGradientBoundStatement`).

The other 9 declarations are private.

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCert.SecondOrderComplete`. The proof
uses the cutoff of `NavierStokes.Unforced.FreqTr.GradSixDecay`. The theorem is used by
`NavierStokes.Unforced.FracCert.Main` (for `Breakdown.SteadyCert.secondOrderComplete_of`),
`NavierStokes.Unforced.FracCert.SecondOrderWeakLimit` and
`NavierStokes.Unforced.FracCert.HeldStateLimitAProfile`.

## What stays open

Nothing: the inequality is proved for all fields of the stated class. The field is assumed to
be in `L⁶`; the inequality does not give this.
-/

@[expose] public section

open scoped ContDiff ENNReal NNReal
open MeasureTheory Filter Topology
open scoped Convolution

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace SixthGradientBoundInternal

open Breakdown.Freq.Internal.GradSixDecay

private theorem six_bound_of_weak (g : Space → Space) (c : Fin 3 → Space → Space) (E : Space → ℝ)
    (hg6 : MemLp g 6 volume) (hE : Integrable E) (hdom : ∀ z, ∑ j : Fin 3, ‖c j z‖ ^ 2 ≤ E z)
    (hw : ∀ ψ : Space → ℝ, IsTestScalar ψ → ∀ j : Fin 3,
      ∫ y, (fderiv ℝ ψ y (unitVector j)) • g y = -∫ y, ψ y • c j y) :
    eLpNorm g 6 volume ≤
      (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) ((2 : NNReal) : ℝ) : ℝ≥0∞) *
        ENNReal.ofReal (3 * Real.sqrt (∫ y, E y)) := by
  have hloc : LocallyIntegrable g volume := hg6.locallyIntegrable (by norm_num)
  have hgi : Integrable (fun y => ‖g y‖ ^ 6) := (memLp_six_iff hg6.aestronglyMeasurable).1 hg6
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
  have hw6 : ∀ n, MemLp ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 6 volume := by
    intro n
    have hm : AEStronglyMeasurable ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
        volume := (hwc n).continuous.aestronglyMeasurable
    refine (memLp_six_iff hm).2 ?_
    exact ((hρi n).integrable_convolution _ hgi).mono' (hm.norm.pow 6) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact normPow_conv_le_of_dom (φ n) g _ hgi 6 (by norm_num) (fun z => le_rfl) y)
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
    (fun n => (hwc n).continuous.aestronglyMeasurable) g hg6.aestronglyMeasurable hae
  exact hlim.trans ((Filter.liminf_le_liminf (Eventually.of_forall hbound)).trans
    (le_of_eq (liminf_const B)))

end SixthGradientBoundInternal

open SixthGradientBoundInternal

theorem sixthGradientBound : SixthGradientBoundStatement := by
  set s : ℝ := ((SNormLESNormFDerivOfEqConst Space (volume : Measure Space) ((2 : NNReal) : ℝ) : NNReal) : ℝ)
    with hs
  refine ⟨729 * s ^ 6, fun v G hvm hv hG hw => ?_⟩
  have hE0 : ∀ y, 0 ≤ entrySq (G y) := fun y => by unfold entrySq; positivity
  have hb := six_bound_of_weak v (fun j y => G y (unitVector j)) (fun y => entrySq (G y)) hv hG
    (fun z => le_rfl) hw
  set I := ∫ y, entrySq (G y) with hI
  have hI0 : 0 ≤ I := integral_nonneg hE0
  set J := ∫ y, ‖v y‖ ^ 6 with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun y => by positivity
  have hs0 : 0 ≤ s := NNReal.coe_nonneg _
  have heq : eLpNorm v 6 volume = ENNReal.ofReal (J ^ ((6 : ℕ) : ℝ)⁻¹) := by
    rw [hv.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    have h6 : ((6 : ℝ≥0∞).toReal) = ((6 : ℕ) : ℝ) := by norm_num
    simp_rw [h6, Real.rpow_natCast]
    rfl
  have hB : (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) ((2 : NNReal) : ℝ) : ℝ≥0∞) *
      ENNReal.ofReal (3 * Real.sqrt I) = ENNReal.ofReal (s * (3 * Real.sqrt I)) := by
    rw [ENNReal.ofReal_mul hs0, hs, ENNReal.ofReal_coe_nnreal]
  rw [heq, hB, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb
  have hp : J = (J ^ ((6 : ℕ) : ℝ)⁻¹) ^ 6 := (Real.rpow_inv_natCast_pow hJ0 (by norm_num)).symm
  rw [hp]
  calc (J ^ ((6 : ℕ) : ℝ)⁻¹) ^ 6 ≤ (s * (3 * Real.sqrt I)) ^ 6 :=
        pow_le_pow_left₀ (by positivity) hb 6
    _ = 729 * s ^ 6 * I ^ 3 := by
        have h : Real.sqrt I ^ 6 = I ^ 3 := by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hI0]
        rw [mul_pow, mul_pow, h]
        ring

end SteadyCert

end Breakdown
