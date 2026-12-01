/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import PDE.Analysis.Complex.Definitions

/-!
# The Picard map on the Fourier side and the symmetries it keeps

## Motivation

A solution on the Fourier side must be the symbol of a real divergence-free field at each time.
This module defines the Picard map and proves that it keeps the two conditions, and that the
nonlinear term does not see changes on null sets. It serves the local existence of the regularity
step of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The Picard map sends a curve `G` to
`Φ(G)(t, ξ) = e^{-4π²(t-a)|ξ|²} F₀(ξ) + ∫ₐᵗ e^{-4π²(t-s)|ξ|²} N(G(s))(ξ) ds`. The nonlinear term
`N(f)` is `-P(ξ)` applied to a sum of convolutions. A convolution does not change when the
factors change on null sets. The projection `P(ξ)` makes `ξ · N(f)(ξ) = 0`. If
`f(-η) = conj f(η)` for almost every `η`, the change of variables `η ↦ -η` in the convolutions
gives `N(f)(-ξ) = conj N(f)(ξ)`. The heat factor is real and even, so both conditions pass to
`Φ(G)(t)`.

## Main results

* **definition** `Breakdown.SmoothFlow.varConstMap`: the Picard map `Φ` with start time `a` and
  initial symbol `F₀`.
* **general lemma** `Breakdown.SmoothFlow.varConstMap_self`: `Φ(G)(a) = F₀`.
* **general lemma** `Breakdown.SmoothFlow.isHsCurve_congr`: a family that agrees almost everywhere,
  at each time of `[a, b]`, with a curve that is continuous in `Hᵐ` is continuous in `Hᵐ`.
* **general lemma** `Breakdown.SmoothFlow.nonlinSymbol_div`: `ξ · N(f)(ξ) = 0` for every symbol `f`
  and every `ξ`.
* **general lemma** `Breakdown.SmoothFlow.nonlinSymbol_neg`: if `f(-η) = conj f(η)` for almost every
  `η`, then `N(f)(-ξ) = conj N(f)(ξ)` for every `ξ`.
* **all** `Breakdown.SmoothFlow.varConstMap_solenoidal`: if `F₀` is solenoidal and `G(s)` has
  the symmetry almost everywhere for all `s` between `a` and `t`, then `Φ(G)(t)` is solenoidal.

## Relations

Uses the definitions of `NavierStokes.Unforced.Uniqueness.RegToolkit`. Used by
`NavierStokes.Unforced.Uniqueness.RegLocal`, by the modules `RegLocalAuxCurvePart1`,
`RegLocalAuxCurvePart4` and `RegLocalAuxEstPart1` to `RegLocalAuxEstPart4` of this folder, and by
`NavierStokes.Unforced.Frac.RegPowerLocal` and `NavierStokes.Unforced.Frac.RegPowerMildMapBasic`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology ComplexConjugate
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- The Picard map on the Fourier side with start time `a` and initial symbol `F₀`. It sends a curve
`G` of symbols to `heatSymbol (t - a) ξ • F₀ ξ + ∫ s in a..t, heatSymbol (t - s) ξ • nonlinSymbol (G
s) ξ` at the time `t` and the frequency `ξ`. -/
def varConstMap (a : ℝ) (F₀ : Space → Coef) (G : ℝ → Space → Coef) (t : ℝ) (ξ : Space) : Coef :=
  ((heatSymbol (t - a) ξ : ℝ) : ℂ) • F₀ ξ +
    ∫ s in a..t, ((heatSymbol (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (G s) ξ

/-- At the start time `a` the Picard map gives the initial symbol: `varConstMap a F₀ G a = F₀`. -/
theorem varConstMap_self (a : ℝ) (F₀ : Space → Coef) (G : ℝ → Space → Coef) :
    varConstMap a F₀ G a = F₀ := by
  funext ξ
  simp [varConstMap, heatSymbol]

/-- A family that agrees almost everywhere, at each time of `[a, b]`, with a curve that is
continuous in `Hᵐ` is continuous in `Hᵐ`. -/
theorem isHsCurve_congr {m : ℕ} {F G : ℝ → Space → Coef} {a b : ℝ}
    (hG : IsHsCurve m G a b) (h : ∀ t ∈ Icc a b, F t =ᵐ[volume] G t) :
    IsHsCurve m F a b := by
  obtain ⟨h1, h2⟩ := hG
  refine ⟨fun t ht => ?_, fun t₀ ht₀ => ?_⟩
  · obtain ⟨hm, hs⟩ := h1 t ht
    refine ⟨hm.congr (h t ht).symm, ?_⟩
    have hEq : hsNormSq m (F t) = hsNormSq m (G t) := by
      unfold hsNormSq
      refine lintegral_congr_ae ?_
      filter_upwards [h t ht] with ξ hξ
      rw [hξ]
    rw [hEq]
    exact hs
  · refine Tendsto.congr' ?_ (h2 t₀ ht₀)
    filter_upwards [self_mem_nhdsWithin] with t ht
    unfold hsNormSq
    refine lintegral_congr_ae ?_
    filter_upwards [h t ht, h t₀ ht₀] with ξ e1 e2
    simp [Pi.sub_apply, e1, e2]

private theorem dot_divFreeC (ξ : Space) (z : Coef) :
    ∑ i, ((ξ i : ℝ) : ℂ) * divFreeC ξ z i = 0 := by
  have hf : ∀ i, freqVec ξ i = ((ξ i : ℝ) : ℂ) := fun i => rfl
  have hl : ∀ i, divFreeC ξ z i = z i -
      (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * (∑ k, ((ξ k : ℝ) : ℂ) * z k) * ((ξ i : ℝ) : ℂ) := by
    intro i
    simp [divFreeC, hf]
  simp only [hl]
  have hs : ∑ i, ((ξ i : ℝ) : ℂ) * ((ξ i : ℝ) : ℂ) = (((‖ξ‖ ^ 2 : ℝ)) : ℂ) := by
    rw [← sum_sq_coord]
    push_cast
    refine Finset.sum_congr rfl fun i _ => by ring
  by_cases h0 : ξ = 0
  · simp [h0]
  have hn : (‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hexp : ∑ i, ((ξ i : ℝ) : ℂ) * (z i -
      (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * (∑ k, ((ξ k : ℝ) : ℂ) * z k) * ((ξ i : ℝ) : ℂ)) =
      (∑ k, ((ξ k : ℝ) : ℂ) * z k) - (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * (∑ k, ((ξ k : ℝ) : ℂ) * z k) *
        ∑ i, ((ξ i : ℝ) : ℂ) * ((ξ i : ℝ) : ℂ) := by
    generalize hS : (∑ k, ((ξ k : ℝ) : ℂ) * z k) = S
    generalize ((((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) = c
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, hs]
  have hc : (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * (((‖ξ‖ ^ 2 : ℝ)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hn, Complex.ofReal_one]
  linear_combination (-(∑ k, ((ξ k : ℝ) : ℂ) * z k)) * hc

/-- `ξ · nonlinSymbol f ξ = 0` for every symbol `f` and every `ξ`. -/
theorem nonlinSymbol_div (f : Space → Coef) (ξ : Space) :
    ∑ i, ((ξ i : ℝ) : ℂ) * nonlinSymbol f ξ i = 0 := by
  have h := dot_divFreeC ξ (advectionSymbol f ξ)
  simp only [nonlinSymbol]
  simp only [PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib, h, neg_zero]

private def conjVecIso : Coef →ₗᵢ[ℝ] Coef where
  toLinearMap := conjVec.toLinearMap
  norm_map' z := by
    simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.norm_eq, conjVec_apply, norm_star]

private theorem convC_neg {u v u' v' : Space → ℂ} (hu : ∀ᵐ η ∂volume, u (-η) = star (u' η))
    (hv : ∀ᵐ η ∂volume, v (-η) = star (v' η)) (ξ : Space) :
    convC u v (-ξ) = star (convC u' v' ξ) := by
  unfold convC
  rw [← integral_neg_eq_self]
  have hv' : ∀ᵐ η ∂(volume : Measure Space), v (-(ξ - η)) = star (v' (ξ - η)) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume ξ).ae hv
  refine (integral_congr_ae ?_).trans integral_conj
  filter_upwards [hu, hv'] with η h1 h2
  have : -ξ - -η = -(ξ - η) := by abel
  rw [this, h1, h2]
  simp

private theorem advectionBilin_neg {f : Space → Coef} (h : ∀ᵐ η ∂volume, f (-η) = conjVec (f η))
    (ξ : Space) : advectionBilin f f (-ξ) = conjVec (advectionBilin f f ξ) := by
  ext i
  simp only [advectionBilin, Freq.conjVec_apply, PiLp.toLp_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine convC_neg ?_ ?_ ξ
  · filter_upwards [h] with η hη
    rw [hη, Freq.conjVec_apply]
  · filter_upwards [h] with η hη
    rw [hη, Freq.conjVec_apply]
    simp [Complex.conj_ofReal]

/-- If `f (-η) = conjVec (f η)` for almost every `η`, then
`nonlinSymbol f (-ξ) = conjVec (nonlinSymbol f ξ)` for every `ξ`. -/
theorem nonlinSymbol_neg {f : Space → Coef} (h : ∀ᵐ η ∂volume, f (-η) = conjVec (f η)) (ξ : Space) :
    nonlinSymbol f (-ξ) = conjVec (nonlinSymbol f ξ) := by
  simp only [nonlinSymbol, advectionSymbol, advectionBilin_neg h, divFreeC_neg_conj, map_neg]

/-- If `F₀` is solenoidal and `G s (-η) = conjVec (G s η)` for almost every `η` and all `s` between
`a` and `t`, then `varConstMap a F₀ G t` is solenoidal. Solenoidal (`IsSolenoidalSymbol f`) means
`ξ · f ξ = 0` and `f (-ξ) = conjVec (f ξ)` for every `ξ`. -/
theorem varConstMap_solenoidal {a : ℝ} {F₀ : Space → Coef} {G : ℝ → Space → Coef} {t : ℝ}
    (h0 : IsSolenoidalSymbol F₀) (hG : ∀ s ∈ uIcc a t, ∀ᵐ η ∂volume, G s (-η) = conjVec (G s η)) :
    IsSolenoidalSymbol (varConstMap a F₀ G t) := by
  have hr : ∀ r : ℝ, star ((r : ℂ)) = r := fun r => Complex.conj_ofReal r
  intro ξ
  constructor
  · rw [← Freq.inner_freqVec]
    simp only [varConstMap, inner_add_right, inner_smul_right]
    rw [Freq.inner_freqVec, (h0 ξ).1, mul_zero, zero_add]
    by_cases hi : IntervalIntegrable (fun s => ((heatSymbol (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (G s) ξ)
      volume a t
    · have hc := (innerSL ℂ (freqVec ξ)).intervalIntegral_comp_comm hi
      change (innerSL ℂ (freqVec ξ)) _ = 0
      rw [← hc]
      simp [Freq.inner_freqVec, nonlinSymbol_div]
    · rw [intervalIntegral.integral_undef hi, inner_zero_right]
  · simp only [varConstMap, heatSymbol, norm_neg, map_add]
    congr 1
    · rw [(h0 ξ).2]
      ext i
      simp only [conjVec_apply, PiLp.smul_apply, smul_eq_mul, star_mul', hr]
    · have : ∀ s ∈ uIcc a t, ((Real.exp (-(4 * π ^ 2 * (t - s) * ‖ξ‖ ^ 2)) : ℝ) : ℂ) •
          nonlinSymbol (G s) (-ξ) = conjVecIso (((Real.exp (-(4 * π ^ 2 * (t - s) * ‖ξ‖ ^ 2)) : ℝ) : ℂ) •
          nonlinSymbol (G s) ξ) := by
        intro s hs
        rw [nonlinSymbol_neg (hG s hs)]
        ext i
        change _ = conjVec _ i
        simp only [conjVec_apply, PiLp.smul_apply, smul_eq_mul, star_mul', hr]
      rw [intervalIntegral.integral_congr this, LinearIsometry.intervalIntegral_comp_comm]
      rfl

end Breakdown.SmoothFlow
