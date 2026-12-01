/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegPhysAuxProductPart1
public import PDE.Analysis.Complex.Definitions

/-!
# The inverse Fourier transform turns convolutions into products

## Motivation

The advection term `(u · ∇)u` is a product in physical space and a convolution on the Fourier
side. This module proves the link, and with it the formula for the advection term of a physical
field. It serves the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

For integrable `a` and `b`, `𝓕⁻¹(a ∗ b) = 𝓕⁻¹a · 𝓕⁻¹b` at every point: the phase
`e^{2πi x·ξ}` factors as `e^{2πi x·η} e^{2πi x·(ξ-η)}` and the theorem of Fubini separates the two
integrals. The inverse Fourier transform is linear on integrable symbols and acts component by
component. If `g(-ξ)` is the conjugate of `g(ξ)`, then `𝓕⁻¹g` is real. For a solenoidal symbol
the components of `𝓕⁻¹f(x)` are therefore real, and the symbol `2πi (ξ · u(x)) f` has the same
physical field at `x` as the advection symbol.

## Main results

All names are in the namespace `Breakdown.SmoothFlow.Internal.ConvProduct`.

* **general lemma** `Breakdown.SmoothFlow.Internal.ConvProduct.freqTrInv_convC`: for integrable `a`,
  `b` and every `x`, `𝓕⁻¹(a ∗ b)(x) = 𝓕⁻¹a(x) 𝓕⁻¹b(x)`.
* **general lemma** `Breakdown.Freq.freqTrInv_coord` (in `NavierStokes.Unforced.FreqTr.Basic`),
  `Breakdown.SmoothFlow.Internal.ConvProduct.freqTrInv_sum`: the inverse Fourier transform of an
  integrable vector symbol is taken component by component, and it is additive on finite sums of
  integrable symbols.
* **general lemma** `Breakdown.SmoothFlow.Internal.ConvProduct.freqTrInv_conj_symm`: if
  `g(-ξ) = conj g(ξ)` for every `ξ`, then `𝓕⁻¹g(x)` is real.
* **all** `Breakdown.SmoothFlow.Internal.ConvProduct.physField_freqInner_eq`: for a solenoidal
  symbol `f` that is integrable for every polynomial weight and every `x`, the physical field
  of `2πi (ξ · u(x)) f(ξ)` at `x` equals the physical field of the advection symbol of `f` at
  `x`, where `u` is the physical field of `f`.
* And 3 further lemmas on the inverse Fourier integral.

## Relations

Uses `NavierStokes.Unforced.Uniqueness.RegPhysAuxProductPart1`. Used by
`NavierStokes.Unforced.Uniqueness.RegPhysAuxProduct`, and by
`NavierStokes.Unforced.FracCert.DecayPressureRep`,
`NavierStokes.Unforced.FracCert.DecayFixedPointGradient`,
`NavierStokes.Unforced.FracCert.FarFieldGradientFree` and
`NavierStokes.Unforced.FracCert.ProfileSymbolEquation`.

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

namespace Internal.ConvProduct

theorem integrable_char_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : Space → E}
    (hu : Integrable u) (x : Space) :
    Integrable (fun v => ((𝐞 (inner ℝ v x) : Circle) : ℂ) • u v) := by
  refine hu.norm.mono' ?_ ?_
  · exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))).aestronglyMeasurable.smul
      hu.aestronglyMeasurable
  · filter_upwards with v
    rw [norm_smul, Circle.norm_coe, one_mul]

theorem freqTrInv_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (u : Space → E)
    (x : Space) : 𝓕⁻ u x = ∫ v, ((𝐞 (inner ℝ v x) : Circle) : ℂ) • u v := by
  rw [Real.fourierInv_eq]
  simp only [Circle.smul_def]

theorem freqTrInv_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ : Fin 3 → Space → E}
    (hφ : ∀ j, Integrable (φ j)) (x : Space) :
    𝓕⁻ (fun ξ => ∑ j, φ j ξ) x = ∑ j, 𝓕⁻ (φ j) x := by
  simp only [freqTrInv_eq_integral, Finset.smul_sum]
  exact integral_finsetSum _ fun j _ => integrable_char_smul (hφ j) x

theorem freqTrInv_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ)
    (φ : Space → E) (x : Space) : 𝓕⁻ (fun ξ => c • φ ξ) x = c • 𝓕⁻ φ x := by
  simp only [freqTrInv_eq_integral]
  rw [← integral_smul]
  congr 1
  funext v
  rw [smul_comm]

/-- For integrable `a`, `b` and every `x`, `𝓕⁻¹(a ∗ b)(x) = 𝓕⁻¹a(x) 𝓕⁻¹b(x)`. -/
theorem freqTrInv_convC {a b : Space → ℂ} (ha : Integrable a) (hb : Integrable b) (x : Space) :
    𝓕⁻ (convC a b) x = 𝓕⁻ a x * 𝓕⁻ b x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    convC_eq_convolution]
  exact Real.fourier_mul_convolution_eq ha hb (-x)

/-- If `g(-ξ) = conj g(ξ)` for every `ξ`, then `𝓕⁻¹g(x)` is real. -/
theorem freqTrInv_conj_symm {g : Space → ℂ} (hg : ∀ ξ, g (-ξ) = conj (g ξ)) (x : Space) :
    conj (𝓕⁻ g x) = 𝓕⁻ g x := by
  have key : ∀ v : Space, conj (((𝐞 (inner ℝ (-v) x) : Circle) : ℂ) • g (-v)) =
      ((𝐞 (inner ℝ v x) : Circle) : ℂ) • g v := by
    intro v
    rw [inner_neg_left, hg, smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_conj,
      AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]
  calc conj (𝓕⁻ g x) = ∫ v, conj (((𝐞 (inner ℝ v x) : Circle) : ℂ) • g v) := by
        rw [freqTrInv_eq_integral, integral_conj]
    _ = ∫ v, conj (((𝐞 (inner ℝ (-v) x) : Circle) : ℂ) • g (-v)) :=
        (integral_neg_eq_self (fun v => conj (((𝐞 (inner ℝ v x) : Circle) : ℂ) • g v)) volume).symm
    _ = ∫ v, ((𝐞 (inner ℝ v x) : Circle) : ℂ) • g v := by
        congr 1
        funext v
        exact key v
    _ = 𝓕⁻ g x := (freqTrInv_eq_integral g x).symm

/-- The physical field of `ξ ↦ 2πi (ξ · u(x)) f(ξ)` at `x` equals the physical field of
`advectionSymbol f` at `x`, where `u = physField f`. Here `f` is a solenoidal symbol
(`IsSolenoidalSymbol`) that is integrable for every polynomial weight `polyWeight k`. -/
theorem physField_freqInner_eq {f : Space → Coef} (hf : ∀ k, MemLp f 1 (polyWeight k))
    (hsol : IsSolenoidalSymbol f) (x : Space) :
    physField (fun ξ => (2 * (π : ℂ) * Complex.I * ((inner ℝ ξ (physField f x) : ℝ) : ℂ)) • f ξ) x =
      physField (advectionSymbol f) x := by
  set h := physField f x with hhdef
  have hfi : Integrable f := integrable_of_memLp_polyWeight (hf 0)
  have hfj : ∀ j, Integrable (fun η => f η j) := fun j =>
    integrable_of_memLp_polyWeight (memLp_polyWeight_apply (hf 0) j)
  have hphi : ∀ j, Integrable (fun η : Space => (2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ)) • f η) :=
    fun j => integrable_of_memLp_polyWeight (memLp_freq_smul (hf 1) j)
  have hb : ∀ j i, Integrable (fun η : Space => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * f η i) :=
    fun j i => integrable_of_memLp_polyWeight (memLp_freq_smul (memLp_polyWeight_apply (hf 1) i) j)
  have hconv : ∀ j i, Integrable (convC (fun η => f η j)
      (fun η : Space => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * f η i)) := fun j i =>
    integrable_of_memLp_polyWeight (memLp_convC (memLp_polyWeight_apply (hf 0) j)
      (memLp_freq_smul (memLp_polyWeight_apply (hf 1) i) j))
  have hadv : Integrable (advectionSymbol f) :=
    integrable_of_memLp_polyWeight (memLp_advectionSymbol_aux hf 0)
  have hreal : ∀ j, (𝓕⁻ (fun η => f η j) x).im = 0 := by
    intro j
    refine Complex.conj_eq_iff_im.mp (freqTrInv_conj_symm (fun ξ => ?_) x)
    rw [(hsol ξ).2]
    rfl
  have hh : ∀ j, h j = (𝓕⁻ (fun η => f η j) x).re := by
    intro j
    rw [← Freq.freqTrInv_coord hfi]
    rfl
  have hF : (fun ξ : Space => (2 * (π : ℂ) * Complex.I * ((inner ℝ ξ h : ℝ) : ℂ)) • f ξ) =
      fun ξ => ∑ j, ((h j : ℝ) : ℂ) • ((2 * (π : ℂ) * Complex.I * ((ξ j : ℝ) : ℂ)) • f ξ) := by
    funext ξ
    simp only [smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  have hL : 𝓕⁻ (fun ξ : Space => (2 * (π : ℂ) * Complex.I * ((inner ℝ ξ h : ℝ) : ℂ)) • f ξ) x =
      ∑ j, ((h j : ℝ) : ℂ) • 𝓕⁻ (fun ξ : Space => (2 * (π : ℂ) * Complex.I * ((ξ j : ℝ) : ℂ)) • f ξ) x := by
    rw [hF, freqTrInv_sum (φ := fun j ξ => ((h j : ℝ) : ℂ) • ((2 * (π : ℂ) * Complex.I * ((ξ j : ℝ) : ℂ)) • f ξ))
      (fun j => by exact (hphi j).smul ((h j : ℝ) : ℂ))]
    exact Finset.sum_congr rfl fun j _ => freqTrInv_const_smul _ _ x
  ext i
  change (𝓕⁻ (fun ξ : Space => (2 * (π : ℂ) * Complex.I * ((inner ℝ ξ h : ℝ) : ℂ)) • f ξ) x i).re =
    (𝓕⁻ (advectionSymbol f) x i).re
  rw [hL, Freq.freqTrInv_coord hadv]
  have hR : (fun ξ => advectionSymbol f ξ i) = fun ξ => ∑ j, convC (fun η => f η j)
      (fun η : Space => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * f η i) ξ := by
    funext ξ
    exact advectionSymbol_apply f ξ i
  rw [hR, freqTrInv_sum (φ := fun j => convC (fun η => f η j)
      (fun η : Space => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * f η i)) (fun j => hconv j i)]
  have hc : ∀ j, (𝓕⁻ (fun ξ : Space => (2 * (π : ℂ) * Complex.I * ((ξ j : ℝ) : ℂ)) • f ξ) x) i =
      𝓕⁻ (fun η : Space => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * f η i) x := by
    intro j
    rw [Freq.freqTrInv_coord (hphi j)]
    rfl
  rw [WithLp.ofLp_sum, Finset.sum_apply, Complex.re_sum, Complex.re_sum]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  simp only [hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [freqTrInv_convC (hfj j) (hb j i), Complex.mul_re, Complex.mul_re, hreal j, Complex.ofReal_re,
    Complex.ofReal_im, hh j]

end Internal.ConvProduct

end Breakdown.SmoothFlow
