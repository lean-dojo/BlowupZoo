/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.DecayFixedPointParts
public import NavierStokes.Unforced.FracCert.WeakRegular
public import NavierStokes.Unforced.FracCert.WeakSymbolL1
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxProductPart2
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxDeriv
public import NavierStokes.Unforced.FreqTr.NiceApprox
import PDE.Analysis.Complex.Definitions

/-!
# The profile field is orthogonal to gradient fields

## Motivation

The fixed point identity `V = T(V ⊗ V)` is tested against all fields whose symbol is smooth,
of compact support and zero near the origin. Such a field has a gradient part. This module
shows that `V` pairs to zero with it, the proposition `ProfileGradientFreeStatement`. It
serves the analogue with fractional dissipation of the step "a weak profile is a profile"
(question `unforced`).

## The idea

`V = profileField U` is the real inverse Fourier transform of a symbol `h` that is
integrable and satisfies `ξ·h(ξ) = 0` at every `ξ` (the representative
`cleanSymbol (symbolX U)`). The test field is the real inverse transform of a symbol
`q(ξ) = c(ξ) ξ`. Parseval's identity for the inverse transform, `∫ 𝓕⁻a · b = ∫ a · 𝓕⁻b`,
and Fourier inversion give `∫ V·φ_q = Re ∑ᵢ ∫ hᵢ(ξ) qᵢ(-ξ) dξ`. The integrand is
`-c(-ξ) (ξ·h(ξ)) = 0`.

## Main results

* **all** `Breakdown.FracCert.profileGradientFree`: the proposition
  `ProfileGradientFreeStatement`: for `U` with all moments and every smooth `q` of compact
  support with `q(-ξ) = conj q(ξ)`, zero near the origin and of the form `q(ξ) = c(ξ) ξ`,
  `∫ profileField U · physField q = 0`. No hypothesis.

## Relations

The statement is defined in `NavierStokes.Unforced.FracCert.DecayFixedPointParts`. The
proof uses `Breakdown.FracCert.symbolL1OfMoments` and the representative
`Breakdown.FracCert.WeakRegularInternal.cleanSymbol` of
`NavierStokes.Unforced.FracCert.WeakRegular`. `NavierStokes.Unforced.FracCert.Main` passes
the result to `Breakdown.FracCert.fixedPointAnnulus_of`;
`NavierStokes.Unforced.FracCert.FarFieldPairing` uses the two lemmas on the inverse
transform.

The module uses the shared lemmas `Breakdown.pair_scalar` and
`Breakdown.continuous_inverseTransform_of` of `NavierStokes.Unforced.Uniqueness.RegPhysAuxDeriv`,
and `Breakdown.norm_inverseTransform_le_of` of `NavierStokes.Unforced.Space.Measure`.

## What stays open

Nothing: the statement is proved without hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform SchwartzMap ComplexConjugate

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

namespace DecayGradientInternal

end DecayGradientInternal

open DecayGradientInternal in
theorem profileGradientFree : ProfileGradientFreeStatement := by
  intro U hM q hqh hqs hqc _ hqf
  obtain ⟨c, hc⟩ := hqf
  have hw := WeakRegularInternal.moments_clean U (symbolL1OfMoments U hM).1
  set h := WeakRegularInternal.cleanSymbol (symbolX U) with hdef
  have hmeas : AEStronglyMeasurable h volume :=
    (aesm_symbolX U).congr
      (WeakRegularInternal.cleanSymbol_ae (WeakRegularInternal.goodSet_ae U)).symm
  have hI : Integrable h := by
    have h0 := hw 0
    simp only [pow_zero, one_mul] at h0
    exact (integrable_norm_iff hmeas).1 h0
  have hdiv := WeakRegularInternal.cleanSymbol_div (symbolX U)
  let M := hqc.toSchwartzMap hqs
  have hMq : ⇑M = q := rfl
  have hreal : ∀ y, conjVec ((𝓕⁻ M) y) = (𝓕⁻ M) y :=
    Internal.NiceApprox.freqTrInv_conj M (fun ξ => hqh ξ)
  have eq' : physField q = fun y => realVec ((𝓕⁻ M) y) := WeakRegularInternal.physField_of_rapid M rfl
  show ∫ y, inner ℝ (physField (symbolX U) y) (physField q y) = 0
  rw [← WeakRegularInternal.physField_clean U, eq']
  have hMi : Integrable q := by rw [← hMq]; exact M.integrable
  have hqi : ∀ i : Fin 3, Integrable (fun ξ => q ξ i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℂ) i).integrable_comp hMi
  have hhi : ∀ i : Fin 3, Integrable (fun ξ => h ξ i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℂ) i).integrable_comp hI
  have eB : ∀ y i, ((𝓕⁻ M) y) i = 𝓕⁻ (fun ξ => q ξ i) y := fun y i => by
    rw [SchwartzMap.fourierInv_coe, hMq]
    exact Freq.freqTrInv_coord hMi y i
  have eA : ∀ y i, (𝓕⁻ h y) i = 𝓕⁻ (fun ξ => h ξ i) y := fun y i =>
    Freq.freqTrInv_coord hI y i
  have hBi : ∀ i : Fin 3, Integrable (fun y => 𝓕⁻ (fun ξ => q ξ i) y) := fun i => by
    have := (EuclideanSpace.proj (𝕜 := ℂ) i).integrable_comp ((𝓕⁻ M).integrable (μ := volume))
    refine this.congr (ae_of_all _ fun y => ?_)
    exact eB y i
  have hpt : ∀ y, inner ℝ (physField h y) (realVec ((𝓕⁻ M) y)) =
      (∑ i : Fin 3, 𝓕⁻ (fun ξ => h ξ i) y * 𝓕⁻ (fun ξ => q ξ i) y).re := by
    intro y
    rw [physField, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have him : (((𝓕⁻ M) y) i).im = 0 := by
      have e : star (((𝓕⁻ M) y) i) = ((𝓕⁻ M) y) i := congrArg (fun w : Coef => w i) (hreal y)
      exact Complex.conj_eq_iff_im.1 e
    rw [← eA, ← eB, Complex.mul_re, him, mul_zero, sub_zero]
    have er : ∀ z : Coef, realVec z i = (z i).re := fun z => rfl
    rw [er, er, RCLike.inner_apply, conj_trivial, mul_comm]
  refine (integral_congr_ae (ae_of_all _ fun y => hpt y)).trans ?_
  have hAB : ∀ i : Fin 3, Integrable (fun y => 𝓕⁻ (fun ξ => h ξ i) y * 𝓕⁻ (fun ξ => q ξ i) y) := by
    intro i
    exact (hBi i).bdd_mul (c := ∫ ξ, ‖h ξ i‖) (continuous_inverseTransform_of (hhi i)).aestronglyMeasurable
      (ae_of_all _ fun y => norm_inverseTransform_le_of _ y)
  show ∫ y, RCLike.re (∑ i : Fin 3, 𝓕⁻ (fun ξ => h ξ i) y * 𝓕⁻ (fun ξ => q ξ i) y) = 0
  rw [integral_re (integrable_finsetSum _ fun i _ => hAB i), integral_finsetSum _ fun i _ => hAB i]
  have hinv : ∀ (i : Fin 3) (ξ : Space), 𝓕⁻ (𝓕⁻ (fun ζ => q ζ i)) ξ = q (-ξ) i := by
    intro i ξ
    rw [Real.fourierInv_eq_fourier_neg]
    have hcont : Continuous (fun ζ => q ζ i) := (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hqs.continuous
    have hFi : Integrable (𝓕 (fun ζ => q ζ i)) := by
      refine ((hBi i).comp_neg).congr (ae_of_all _ fun x => ?_)
      show 𝓕⁻ (fun ζ => q ζ i) (-x) = 𝓕 (fun ζ => q ζ i) x
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    exact congrFun (hcont.fourier_fourierInv_eq (hqi i) hFi) (-ξ)
  have hpair : ∀ i : Fin 3, ∫ y, 𝓕⁻ (fun ξ => h ξ i) y * 𝓕⁻ (fun ξ => q ξ i) y =
      ∫ ξ, h ξ i * q (-ξ) i := by
    intro i
    rw [pair_scalar (hhi i) (hBi i)]
    simp_rw [hinv]
  simp_rw [hpair]
  obtain ⟨Cq, hCq⟩ : ∃ C, ∀ ξ, ‖q (-ξ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hqs.continuous.bounded_above_of_compact_support hqc
    exact ⟨C, fun ξ => hC (-ξ)⟩
  have hHQ : ∀ i : Fin 3, Integrable (fun ξ => h ξ i * q (-ξ) i) := by
    intro i
    refine (hhi i).mul_bdd (c := Cq) ?_ (ae_of_all _ fun ξ => (PiLp.norm_apply_le _ _).trans (hCq ξ))
    exact ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp (hqs.continuous.comp continuous_neg)).aestronglyMeasurable
  rw [← integral_finsetSum _ fun i _ => hHQ i]
  have hz : ∀ ξ, ∑ i : Fin 3, h ξ i * q (-ξ) i = 0 := by
    intro ξ
    have e : ∀ i : Fin 3, h ξ i * q (-ξ) i = -(c (-ξ) * (((ξ i : ℝ) : ℂ) * h ξ i)) := by
      intro i
      rw [hc]
      simp [freqVec, complexifyVec]
      ring
    simp_rw [e]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hdiv ξ, mul_zero, neg_zero]
  simp_rw [hz]
  simp

end Breakdown.FracCert
