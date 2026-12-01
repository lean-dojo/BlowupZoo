/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StatementsSmooth
public import NavierStokes.Unforced.Frac.OpIntegrable
public import PDE.Analysis.Complex.Definitions

/-!
# The `L¹` norm of a symbol from two of its moments

## Motivation

The moment step of the smoothing induction needs the `L¹` norm of the symbol of the solution,
which bounds the solution uniformly in space. This module bounds it by the moment of order
one and a moment of order `s > 3/2`. It serves the step "a weak rotating profile is a
profile" of the analogue with fractional dissipation (question `unforced`).

## The idea

By the inequality of Cauchy and Schwarz on a set `S`,
`∫_S |f| ≤ (∫_S |ξ|^{-2a})^{1/2} (∫ |ξ|^{2a} |f|²)^{1/2}`. On the unit ball take `a = 1`: the
function `|ξ|⁻²` is integrable near zero in dimension three. Outside the unit ball take
`a = s`: the function `|ξ|^{-2s}` is integrable at infinity because `2s > 3`.

## Main results

* **all** `Breakdown.FracCert.supFromGain`: for `s > 3/2` there is `C` such that every `x` in
  `X` with `fracHomSq s x < ∞` satisfies
  `freqL1Norm (symbolX x) ≤ C ((homNormSq 1 (symbolX x))^{1/2} + (fracHomSq s x)^{1/2})`
  (`SupFromGainStatement`).
* **general lemma** `Breakdown.FracCert.SmoothSupGainInternal.weighted_bound`: the weighted
  inequality of Cauchy and Schwarz above, for every set `S` and every real `a`.

There is 1 further lemma.

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCert.StatementsSmooth`. The module
imports `NavierStokes.Unforced.Frac.OpIntegrable` for the integrability of powers of `|ξ|`.
`NavierStokes.Unforced.FracCert.Main` passes the theorem to
`Breakdown.FracCert.mildSmoothing_of`.

## What stays open

Nothing: the bound is proved for all `s > 3/2`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Metric
open scoped ENNReal

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

namespace SmoothSupGainInternal

theorem weighted_bound (f : Space → Coef) (hf : AEMeasurable (fun ξ => ‖f ξ‖ₑ)) (S : Set Space)
    (a : ℝ) :
    ∫⁻ ξ in S, ‖f ξ‖ₑ ≤ (∫⁻ ξ in S, ENNReal.ofReal (‖ξ‖ ^ (-(2 * a)))) ^ (1 / 2 : ℝ) *
      (∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * a)) * ‖f ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hne : ∀ᵐ ξ ∂(volume.restrict S), ξ ≠ (0 : Space) := by
    refine ae_restrict_of_ae ?_
    have := (measure_eq_zero_iff_ae_notMem (μ := (volume : Measure Space)) (s := {0})).1
      (measure_singleton 0)
    simpa using this
  have hpt : ∀ᵐ ξ ∂(volume.restrict S), ‖f ξ‖ₑ = ((fun ξ : Space => ENNReal.ofReal (‖ξ‖ ^ (-a))) *
      (fun ξ : Space => ENNReal.ofReal (‖ξ‖ ^ a) * ‖f ξ‖ₑ)) ξ := by
    filter_upwards [hne] with ξ hξ
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [lintegral_congr_ae hpt]
  have hmF : AEMeasurable (fun ξ : Space => ENNReal.ofReal (‖ξ‖ ^ (-a))) (volume.restrict S) :=
    (measurable_norm.pow_const _).ennreal_ofReal.aemeasurable
  have hmG : AEMeasurable (fun ξ : Space => ENNReal.ofReal (‖ξ‖ ^ a) * ‖f ξ‖ₑ)
      (volume.restrict S) :=
    (measurable_norm.pow_const _).ennreal_ofReal.aemeasurable.mul hf.restrict
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hmF hmG).trans ?_
  refine mul_le_mul' (le_of_eq ?_) (ENNReal.rpow_le_rpow ?_ (by norm_num))
  · congr 2
    funext ξ
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num),
      ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  · refine (setLIntegral_le_lintegral S _).trans (le_of_eq (lintegral_congr fun ξ => ?_))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num),
      ← Real.rpow_mul (norm_nonneg _), ENNReal.rpow_two]
    ring_nf

theorem symbolX_enorm_aemeasurable (x : X) : AEMeasurable (fun ξ => ‖symbolX x ξ‖ₑ) := by
  have h : AEStronglyMeasurable (symbolX x) := by
    unfold symbolX
    exact ((measurable_const.mul measurable_norm).inv.aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable (x : L2C))
  exact h.eNorm

end SmoothSupGainInternal

open SmoothSupGainInternal

theorem supFromGain : SupFromGainStatement := by
  intro s hs
  set A := ∫⁻ ξ in ball (0 : Space) 1, ENNReal.ofReal (‖ξ‖ ^ (-(2 * (1 : ℝ))))
  set B := ∫⁻ ξ in (ball (0 : Space) 1)ᶜ, ENNReal.ofReal (‖ξ‖ ^ (-(2 * s)))
  have hA : A ≠ ⊤ :=
    ((FracInternal.integrableOn_ball_norm_rpow (s := -(2 * (1 : ℝ))) (by norm_num)).lintegral_lt_top).ne
  have hB : B ≠ ⊤ :=
    ((FracInternal.integrableOn_compl_ball_norm_rpow (s := -(2 * s)) (by linarith)).lintegral_lt_top).ne
  have hA' : A ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA
  have hB' : B ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB
  refine ⟨(A ^ (1 / 2 : ℝ)).toReal + (B ^ (1 / 2 : ℝ)).toReal, fun x _ => ?_⟩
  have hmeas := symbolX_enorm_aemeasurable x
  have h1 := weighted_bound (symbolX x) hmeas (ball 0 1) 1
  have h2 := weighted_bound (symbolX x) hmeas (ball 0 1)ᶜ s
  have hH : ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * (1 : ℝ))) * ‖symbolX x ξ‖ₑ ^ 2 =
      homNormSq 1 (symbolX x) := by
    unfold homNormSq
    refine lintegral_congr fun ξ => ?_
    norm_num
  rw [hH] at h1
  have hwA : A ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((A ^ (1 / 2 : ℝ)).toReal + (B ^ (1 / 2 : ℝ)).toReal) := by
    exact (ENNReal.ofReal_toReal hA').symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ENNReal.toReal_nonneg))
  have hwB : B ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((A ^ (1 / 2 : ℝ)).toReal + (B ^ (1 / 2 : ℝ)).toReal) := by
    exact (ENNReal.ofReal_toReal hB').symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left ENNReal.toReal_nonneg))
  unfold freqL1Norm
  rw [← lintegral_add_compl _ measurableSet_ball, mul_add]
  refine add_le_add (h1.trans ?_) (h2.trans ?_)
  · exact mul_le_mul' hwA le_rfl
  · exact mul_le_mul' hwB le_rfl

end Breakdown.FracCert
