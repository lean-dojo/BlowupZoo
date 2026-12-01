/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FreqTr.Basic
public import NavierStokes.Unforced.Uniqueness.Basic
public import PDE.Analysis.Complex.Coef
public import PDE.Analysis.Complex.Definitions

/-!
# The Navier–Stokes equations on the Fourier side: norms, nonlinear term, Duhamel formula

A symbol is a function `f : ℝ³ → ℂ³`, the Fourier transform of a velocity field; here we define its
Sobolev norms, the nonlinear term `N(f)` and what a solution on the Fourier side is. The main
definition is `Breakdown.SmoothFlow.IsVarConstSymbol`, the Duhamel formula `F(t) = e^{-4π²(t-a)|ξ|²}
F(a) + ∫ₐᵗ e^{-4π²(t-s)|ξ|²} N(F(s)) ds` for `t` in `[a, b]` and every frequency. The modules `Reg*`
of this folder use these definitions, and so do modules of the folders `CertTorus`, `Frac` and
`FracCert`: 141 modules in all.

## Motivation

The regularity step shows that a mild solution from a test field is a smooth solution. It works
with the Fourier transform of the velocity. This module fixes the vocabulary: the Sobolev norms,
the nonlinear term and the notion of solution. It serves the chain from a profile to the breakdown
on `ℝ³` (question `unforced`) and is reused by the torus, certificate and fractional folders.

## The idea

A symbol is a function `f : ℝ³ → ℂ³`, the Fourier transform of a velocity field with the
convention `e^{-2πi x·ξ}`. The Laplacian becomes `-4π² |ξ|²` and the heat flow of viscosity one
becomes the factor `e^{-4π² t |ξ|²}`. The advection term `(u · ∇)v` becomes a sum of
convolutions, the projection onto divergence-free fields becomes the projection `P(ξ)` onto the
plane orthogonal to `ξ`, and the nonlinear term is `N(f) = -P(ξ)` applied to the advection term
of `f` with itself. A solution is a curve `F(t)` of symbols with
`F(t) = e^{-4π²(t-a)|ξ|²} F(a) + ∫ₐᵗ e^{-4π²(t-s)|ξ|²} N(F(s)) ds` at every frequency.

## Main results

Apart from the basic lemmas of its last section, the module contains only definitions.

* **definition** `Breakdown.SmoothFlow.hsNormSq`, `Breakdown.SmoothFlow.homNormSq`: the squared
  norms `‖f‖²_{Hᵐ} = ∫ (1 + |ξ|²)ᵐ |f|² dξ` and `‖f‖²_{Ḣᵏ} = ∫ |ξ|^{2k} |f|² dξ`, with values in
  `[0, ∞]`.
* **definition** `Breakdown.SmoothFlow.freqL1Norm`, `Breakdown.SmoothFlow.gradFreqL1Norm`:
  `∫ |f| dξ` and `∫ |ξ| |f| dξ`.
* **definition** `Breakdown.SmoothFlow.divFreeC`: `P(ξ) z = z - |ξ|⁻² (ξ · z) ξ`.
* **definition** `Breakdown.SmoothFlow.advectionBilin`, `Breakdown.SmoothFlow.advectionSymbol`,
  `Breakdown.SmoothFlow.nonlinSymbol`: the advection term `∑ⱼ fⱼ ∗ (2πi ηⱼ gᵢ)` of two symbols,
  its value at `g = f`, and `N(f)`.
* **definition** `Breakdown.SmoothFlow.pressureSymbol`: the symbol of the pressure,
  `-(ξ · A(ξ)) / (2πi |ξ|²)` with `A` the advection term of `f`.
* **definition** `Breakdown.SmoothFlow.IsSolenoidalSymbol`: `ξ · f(ξ) = 0` and
  `f(-ξ)` is the conjugate of `f(ξ)`, for every `ξ`.
* **definition** `Breakdown.SmoothFlow.IsVarConstSymbol`: the Duhamel formula on `[a, b]`.
* **definition** `Breakdown.SmoothFlow.IsHsCurve`: each `F(t)`, `t` in `[a, b]`, is measurable
  with finite `Hᵐ` norm, and `‖F(t) - F(t₀)‖_{Hᵐ}` tends to zero as `t` tends to `t₀` in `[a, b]`.
* **definition** `Breakdown.SmoothFlow.symbolOf`, `Breakdown.SmoothFlow.physField`,
  `Breakdown.SmoothFlow.physScalar`: the Fourier transform of a real field, and the real part of
  the inverse Fourier transform of a vector or scalar symbol.
* And 3 further definitions: `Breakdown.SmoothFlow.hsWeight`, `Breakdown.SmoothFlow.heatSymbol`,
  `Breakdown.SmoothFlow.convC`.
* **general lemma** `Breakdown.SmoothFlow.hsNormSq_le_of_le`,
  `Breakdown.SmoothFlow.persistHs_add_le`, `Breakdown.SmoothFlow.conjVec_divFreeC_neg`,
  `Breakdown.SmoothFlow.convC_congr_ae`, `Breakdown.SmoothFlow.pm_norm_projC_le` and 23 more, in the
  last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

Uses `NavierStokes.Unforced.FreqTr.Basic` for the complex vectors and
`NavierStokes.Unforced.Uniqueness.Basic`. The definitions are used throughout the modules `Reg*`
of this folder, and by modules of the folders `CertTorus`, `Frac` and `FracCert`; for example
`Breakdown.SmoothFlow.hsNormSq` is used by 74 modules.

## What stays open

Apart from the basic lemmas of the last section, nothing is claimed: the module has no other
theorem. -/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

def hsWeight (m : ℕ) (ξ : Space) : ℝ := (1 + ‖ξ‖ ^ 2) ^ m

def hsNormSq (m : ℕ) (f : Space → Coef) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (hsWeight m ξ) * ‖f ξ‖ₑ ^ 2

def homNormSq (k : ℕ) (f : Space → Coef) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * k)) * ‖f ξ‖ₑ ^ 2

def freqL1Norm (f : Space → Coef) : ℝ≥0∞ := ∫⁻ ξ, ‖f ξ‖ₑ

def gradFreqL1Norm (f : Space → Coef) : ℝ≥0∞ := ∫⁻ ξ, ENNReal.ofReal ‖ξ‖ * ‖f ξ‖ₑ

def heatSymbol (t : ℝ) (ξ : Space) : ℝ := Real.exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2))

/-- `P(ξ) z = z - |ξ|⁻² (ξ · z) ξ`. -/
def divFreeC (ξ : Space) (z : Coef) : Coef :=
  z - ((((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * ∑ i, ((ξ i : ℝ) : ℂ) * z i) • freqVec ξ

def convC (f g : Space → ℂ) (ξ : Space) : ℂ := ∫ η, f η * g (ξ - η)

def advectionBilin (f g : Space → Coef) (ξ : Space) : Coef :=
  WithLp.toLp 2 (fun i => ∑ j, convC (fun η => f η j)
    (fun η => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * g η i) ξ)

def advectionSymbol (f : Space → Coef) : Space → Coef := advectionBilin f f

def nonlinSymbol (f : Space → Coef) (ξ : Space) : Coef := -divFreeC ξ (advectionSymbol f ξ)

/-- The symbol of the pressure, `-(ξ · A(ξ)) / (2πi |ξ|²)` with `A` the advection term of `f`. -/
def pressureSymbol (f : Space → Coef) (ξ : Space) : ℂ :=
  -(∑ i, ((ξ i : ℝ) : ℂ) * advectionSymbol f ξ i) / (2 * (π : ℂ) * Complex.I * (((‖ξ‖ ^ 2 : ℝ)) : ℂ))

/-- `ξ · f(ξ) = 0` and `f(-ξ)` is the conjugate of `f(ξ)`, for every `ξ`. -/
def IsSolenoidalSymbol (f : Space → Coef) : Prop :=
  ∀ ξ, (∑ i, ((ξ i : ℝ) : ℂ) * f ξ i = 0) ∧ f (-ξ) = conjVec (f ξ)

/-- The curve `F` of symbols satisfies the Duhamel formula on `[a, b]`. That is, `F(t, ξ) =
e^(-4π²(t-a)|ξ|²) F(a, ξ) + ∫ₐᵗ e^(-4π²(t-s)|ξ|²) N(F(s))(ξ) ds` for `t` in `[a, b]` and every `ξ`,
where `N = nonlinSymbol` is the nonlinear term. -/
def IsVarConstSymbol (F : ℝ → Space → Coef) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ ξ, F t ξ = ((heatSymbol (t - a) ξ : ℝ) : ℂ) • F a ξ +
    ∫ s in a..t, ((heatSymbol (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ

/-- The curve `F` of symbols is continuous in `Hᵐ` on `[a, b]`. That is, each `F(t)` with `t` in
`[a, b]` is measurable up to a null set with finite `Hᵐ` norm, and the `Hᵐ` norm of `F(t) - F(t₀)`
tends to zero as `t` tends to `t₀` in `[a, b]`, for every `t₀` in `[a, b]`. -/
def IsHsCurve (m : ℕ) (F : ℝ → Space → Coef) (a b : ℝ) : Prop :=
  (∀ t ∈ Icc a b, AEStronglyMeasurable (F t) volume ∧ hsNormSq m (F t) < ⊤) ∧
    ∀ t₀ ∈ Icc a b, Tendsto (fun t => hsNormSq m (F t - F t₀)) (𝓝[Icc a b] t₀) (𝓝 0)

def symbolOf (φ : Space → Space) : Space → Coef := 𝓕 (fun x => complexifyVec (φ x))

def physField (f : Space → Coef) (x : Space) : Space := realVec (𝓕⁻ f x)

def physScalar (g : Space → ℂ) (x : Space) : ℝ := (𝓕⁻ g x).re

end Breakdown.SmoothFlow

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal Topology in
/-- For every `ξ` in `ℝ³` and all `z`, `w` in `ℂ³`,
`SmoothFlow.divFreeC ξ (z - w) = SmoothFlow.divFreeC ξ z - SmoothFlow.divFreeC ξ w`. -/
theorem divFreeC_sub (ξ : Space) (z w : Coef) : SmoothFlow.divFreeC ξ (z - w) = SmoothFlow.divFreeC ξ z - SmoothFlow.divFreeC ξ w := by
  ext i
  simp [SmoothFlow.divFreeC, Fin.sum_univ_three]
  ring

end Breakdown

namespace Breakdown.SmoothFlow

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal FourierTransform Topology

/-- For every `ξ` in `ℝ³` and every `z` in `ℂ³`,
`Freq.conjVec (divFreeC (-ξ) (Freq.conjVec z)) = divFreeC ξ z`. Here `Freq.conjVec` conjugates
each coordinate, and `divFreeC ξ z` is `z` minus `(‖ξ‖ ^ 2)⁻¹ * ∑ i, ξ i * z i` times the
vector `ξ` read in `ℂ³`. -/
theorem conjVec_divFreeC_neg (ξ : Space) (z : Coef) :
    Freq.conjVec (divFreeC (-ξ) (Freq.conjVec z)) = divFreeC ξ z := by
  ext i
  simp [divFreeC, Freq.conjVec, Freq.freqVec, Freq.complexifyVec, map_sum, Complex.conj_ofReal]
  ring

/-- If `g : ℝ³ → ℂ³` is measurable, then `ξ ↦ divFreeC ξ (g ξ)` is measurable. The coefficient
`(‖ξ‖ ^ 2)⁻¹ * ∑ i, ξ i * g ξ i` and the vector `Freq.freqVec ξ` are measurable in `ξ`. -/
theorem measurable_divFreeC_comp {g : Breakdown.Space → Coef} (hg : Measurable g) :
    Measurable (fun ξ => divFreeC ξ (g ξ)) := by
  have hc : ∀ i : Fin 3, Measurable (fun ξ => g ξ i) := fun i =>
    (PiLp.continuous_apply 2 _ i).measurable.comp hg
  have hf : Measurable (fun ξ : Breakdown.Space => Freq.freqVec ξ) := Freq.complexifyVec.continuous.measurable
  have hs : Measurable (fun ξ : Breakdown.Space => ((((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * ∑ i, ((ξ i : ℝ) : ℂ) * g ξ i)) := by
    refine Measurable.mul ?_ (Finset.measurable_sum _ fun i _ => ?_)
    · exact Complex.measurable_ofReal.comp ((measurable_norm.pow_const 2).inv)
    · exact (Complex.measurable_ofReal.comp ((PiLp.continuous_apply 2 _ i).measurable)).mul (hc i)
  unfold divFreeC
  exact hg.sub (hs.smul hf)

/-- For every `m`, the function `hsWeight m` on `ℝ³`, where
`hsWeight m ξ = (1 + ‖ξ‖ ^ 2) ^ m`, is measurable. -/
theorem hsWeight_measurable (m : ℕ) : Measurable (hsWeight m) := by
  unfold hsWeight
  fun_prop

/-- For every real `t` and every `ξ` in `ℝ³`, `0 ≤ heatSymbol t ξ`, where
`heatSymbol t ξ = exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2))`. -/
theorem heatSymbol_nonneg' (t : ℝ) (ξ : Space) : 0 ≤ heatSymbol t ξ := Real.exp_nonneg _

/-- If `p, q : ℝ³ → ℂ` are strongly measurable, then `convC p q` is measurable. The integrand
`(ξ, η) ↦ p η * q (ξ - η)` is strongly measurable on the product, so its integral in `η` is
measurable in `ξ`. -/
theorem measurable_convC_of {p q : Breakdown.Space → ℂ} (hp : StronglyMeasurable p)
    (hq : StronglyMeasurable q) : Measurable (convC p q) := by
  have h : StronglyMeasurable (Function.uncurry fun ξ η : Breakdown.Space => p η * q (ξ - η)) :=
    (hp.comp_measurable measurable_snd).mul (hq.comp_measurable (measurable_fst.sub measurable_snd))
  exact (h.integral_prod_right (ν := (volume : Measure Breakdown.Space))).measurable

/-- For every `ξ` in `ℝ³` and every `z` in `ℂ³`, the complex inner product of `Freq.freqVec ξ`
and `divFreeC ξ z` is zero. For `ξ = 0` the vector `Freq.freqVec ξ` is zero; otherwise
`divFreeC ξ` removes the component of `z` along `Freq.freqVec ξ`, whose norm is `‖ξ‖`. -/
theorem pm_inner_freqVec_projC (ξ : Space) (z : Coef) :
    inner ℂ (Freq.freqVec ξ) (SmoothFlow.divFreeC ξ z) = 0 := by
  by_cases h0 : ξ = 0
  · subst h0
    have : Freq.freqVec 0 = 0 := map_zero Freq.complexifyVec
    rw [this, inner_zero_left]
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hP : SmoothFlow.divFreeC ξ z = z - ((((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * inner ℂ (Freq.freqVec ξ) z) • Freq.freqVec ξ := by
    rw [Freq.inner_freqVec]
    rfl
  rw [hP, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Freq.norm_freqVec]
  have hc : (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 = 1 := by
    have hn' : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp
  linear_combination (-(inner ℂ (Freq.freqVec ξ) z)) * hc

/-- If `m ≤ n`, then `hsNormSq m f ≤ hsNormSq n f` for every `f : ℝ³ → ℂ³`. The weight
`(1 + ‖ξ‖ ^ 2) ^ m` increases with `m`, since `1 ≤ 1 + ‖ξ‖ ^ 2`. -/
theorem hsNormSq_le_of_le {m n : ℕ} (h : m ≤ n) (f : Space → Coef) :
    hsNormSq m f ≤ hsNormSq n f :=
  lintegral_mono fun ξ => by
    gcongr
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg _)) h

/-- For every fixed `ξ` in `ℝ³`, the map `z ↦ divFreeC ξ z` on `ℂ³` is continuous. -/
theorem continuous_projC_fixed (ξ : Space) : Continuous (fun z : Coef => divFreeC ξ z) := by
  unfold divFreeC
  fun_prop

/-- For every `m`, the function `ξ ↦ ENNReal.ofReal (hsWeight m ξ)` from `ℝ³` to `[0, ∞]` is
measurable. -/
theorem pmap_measurable_weight (m : ℕ) :
    Measurable (fun ξ : Space => ENNReal.ofReal (hsWeight m ξ)) :=
  (by fun_prop : Continuous fun ξ : Space => (1 + ‖ξ‖ ^ 2) ^ m).measurable.ennreal_ofReal

/-- For every `n` and every `ξ` in `ℝ³`, `ENNReal.ofReal (hsWeight (n + 1) ξ)` is the product
of `ENNReal.ofReal (hsWeight n ξ)` and `ENNReal.ofReal (1 + ‖ξ‖ ^ 2)`. -/
theorem hsWeight_succ (n : ℕ) (ξ : Space) :
    ENNReal.ofReal (hsWeight (n + 1) ξ) = ENNReal.ofReal (hsWeight n ξ) * ENNReal.ofReal (1 + ‖ξ‖ ^ 2) := by
  unfold hsWeight
  rw [pow_succ, ENNReal.ofReal_mul (by positivity)]

/-- For every `n` and every `ξ` in `ℝ³`, `1 ≤ ENNReal.ofReal (hsWeight n ξ)`: the weight
`(1 + ‖ξ‖ ^ 2) ^ n` is at least one. -/
theorem one_le_hsWeight' (n : ℕ) (ξ : Space) : 1 ≤ ENNReal.ofReal (hsWeight n ξ) := by
  rw [ENNReal.one_le_ofReal]
  unfold hsWeight
  exact one_le_pow₀ (by nlinarith [sq_nonneg ‖ξ‖])

/-- For every `m` and every `f : ℝ³ → ℂ³`, `hsNormSq m (-f) = hsNormSq m f`. -/
theorem hsNormSq_neg (m : ℕ) (f : Space → Coef) : hsNormSq m (-f) = hsNormSq m f := by
  simp [hsNormSq]

end

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal FourierTransform Topology ComplexConjugate

/-- If `a = a'` and `b = b'` almost everywhere on `ℝ³`, then `convC a b ξ = convC a' b' ξ` at
every point `ξ`. The map `η ↦ ξ - η` preserves null sets, so the two integrands agree almost
everywhere. -/
theorem convC_congr_ae {a a' b b' : Breakdown.Space → ℂ} (ha : a =ᵐ[volume] a') (hb : b =ᵐ[volume] b')
    (ξ : Breakdown.Space) : convC a b ξ = convC a' b' ξ := by
  unfold convC
  refine integral_congr_ae ?_
  have hb' : ∀ᵐ η ∂(volume : Measure Breakdown.Space), b (ξ - η) = b' (ξ - η) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume ξ).ae hb
  filter_upwards [ha, hb'] with η h1 h2
  rw [h1, h2]

/-- For all `a, b : ℝ³ → ℂ`, the function `convC a b` is the convolution of Mathlib of `a` and
`b` for the product of `ℂ` and Lebesgue measure:
`convC a b = convolution a b (ContinuousLinearMap.mul ℂ ℂ) volume`. -/
theorem convC_eq_convolution (a b : Space → ℂ) :
    convC a b = convolution a b (ContinuousLinearMap.mul ℂ ℂ) volume := by
  funext ξ
  simp [convC, convolution_def]

end

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal Topology in
/-- For every real `q` and every `ξ` in `ℝ³`, the function `σ ↦ heatSymbol (q - σ) ξ` on `ℝ`,
with its values read as complex numbers, is continuous. -/
theorem continuous_heat_coe (q : ℝ) (ξ : Space) :
    Continuous fun σ : ℝ => ((heatSymbol (q - σ) ξ : ℝ) : ℂ) := by
  unfold heatSymbol
  fun_prop

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal Topology InnerProductSpace ComplexConjugate in
/-- The map `(ξ, z) ↦ divFreeC ξ z` from `ℝ³ × ℂ³` to `ℂ³` is measurable. -/
theorem measurable_divFreeC_pair : Measurable fun q : Space × Coef => divFreeC q.1 q.2 := by
  unfold divFreeC Freq.freqVec
  fun_prop

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal FourierTransform Topology

/-- If `f : ℝ³ → ℂ³` is strongly measurable, then `advectionBilin f f` is measurable. Each
coordinate is a finite sum of functions `convC p q` with `p` and `q` strongly measurable. -/
theorem measurable_advectionBilin_self {f : Space → Coef} (hf : StronglyMeasurable f) :
    Measurable (advectionBilin f f) := by
  unfold advectionBilin
  refine (WithLp.measurable_toLp 2 _).comp ?_
  refine Measurable.of_eval fun i => ?_
  refine Finset.measurable_sum _ fun j _ => measurable_convC_of ?_ ?_
  · exact (PiLp.continuous_apply 2 _ j).comp_stronglyMeasurable hf
  · refine (Continuous.stronglyMeasurable ?_).mul
      ((PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable hf)
    fun_prop

/-- If `f : ℝ³ → ℂ³` is almost everywhere strongly measurable, then for every `m` the function
`ξ ↦ ENNReal.ofReal (hsWeight m ξ) * ‖f ξ‖ₑ ^ 2`, the integrand of `hsNormSq m f`, is almost
everywhere measurable. -/
theorem hsIntegrand_aemeasurable (m : ℕ) {f : Space → Coef}
    (hf : AEStronglyMeasurable f volume) :
    AEMeasurable (fun ξ => ENNReal.ofReal (hsWeight m ξ) * ‖f ξ‖ₑ ^ 2) volume :=
  (ENNReal.measurable_ofReal.comp (hsWeight_measurable m)).aemeasurable.mul (hf.eNorm.pow_const 2)

/-- For every `ξ` in `ℝ³` and every `z` in `ℂ³`, `‖divFreeC ξ z‖ ≤ ‖z‖`. The vector `z` is the
sum of `divFreeC ξ z` and a multiple of `Freq.freqVec ξ`, which are orthogonal, so the
Pythagorean identity applies. -/
theorem pm_norm_projC_le (ξ : Space) (z : Coef) : ‖SmoothFlow.divFreeC ξ z‖ ≤ ‖z‖ := by
  set c : ℂ := (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * ∑ i, ((ξ i : ℝ) : ℂ) * z i with hcdef
  have hz : SmoothFlow.divFreeC ξ z + c • Freq.freqVec ξ = z := by
    show z - c • Freq.freqVec ξ + c • Freq.freqVec ξ = z
    rw [sub_add_cancel]
  have horth : inner ℂ (SmoothFlow.divFreeC ξ z) (c • Freq.freqVec ξ) = 0 := by
    rw [inner_smul_right, ← inner_conj_symm, pm_inner_freqVec_projC, map_zero, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hz] at h
  have hsq : ‖SmoothFlow.divFreeC ξ z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    nlinarith [h, mul_self_nonneg ‖c • Freq.freqVec ξ‖]
  nlinarith [norm_nonneg (SmoothFlow.divFreeC ξ z), norm_nonneg z]

/-- If `f : ℝ³ → ℂ³` is almost everywhere strongly measurable, then for every `g : ℝ³ → ℂ³` and
every `m`, `hsNormSq m (f + g) ≤ 2 * hsNormSq m f + 2 * hsNormSq m g`. Pointwise
`‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2`; the measurability of `f` suffices to split the
integral. -/
theorem hsNormSq_add_le_left (m : ℕ) {f g : Space → Coef}
    (hf : AEStronglyMeasurable f volume) :
    hsNormSq m (f + g) ≤ 2 * hsNormSq m f + 2 * hsNormSq m g := by
  unfold hsNormSq
  calc ∫⁻ ξ, ENNReal.ofReal (hsWeight m ξ) * ‖(f + g) ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ, (2 * (ENNReal.ofReal (hsWeight m ξ) * ‖f ξ‖ₑ ^ 2) +
          2 * (ENNReal.ofReal (hsWeight m ξ) * ‖g ξ‖ₑ ^ 2)) := by
        refine lintegral_mono fun ξ => ?_
        calc ENNReal.ofReal (hsWeight m ξ) * ‖(f + g) ξ‖ₑ ^ 2
            ≤ ENNReal.ofReal (hsWeight m ξ) * (2 * ‖f ξ‖ₑ ^ 2 + 2 * ‖g ξ‖ₑ ^ 2) :=
              mul_le_mul_right (enorm_add_sq_le_coef (f ξ) (g ξ)) _
          _ = _ := by ring
    _ = _ := by
        rw [lintegral_add_left' ?_, lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (by norm_num)]
        exact (((pmap_measurable_weight m).aemeasurable.mul
          (hf.eNorm.pow_const 2))).const_mul _

/-- For every `m` and all `f, g : ℝ³ → ℂ³`, `hsNormSq m (f - g) = hsNormSq m (g - f)`. -/
theorem hsNormSq_sub_comm (m : ℕ) (f g : Space → Coef) :
    hsNormSq m (f - g) = hsNormSq m (g - f) := by
  rw [← neg_sub, hsNormSq_neg]

end

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal Topology InnerProductSpace ComplexConjugate in
/-- For every `ξ` in `ℝ³` and every `z` in `ℂ³`,
`divFreeC (-ξ) (Freq.conjVec z) = Freq.conjVec (divFreeC ξ z)`: the projection at `-ξ` of
the conjugate vector is the conjugate of the projection at `ξ`. -/
theorem divFreeC_neg_conj (ξ : Space) (z : Coef) :
    divFreeC (-ξ) (Freq.conjVec z) = Freq.conjVec (divFreeC ξ z) := by
  rw [← conjVec_divFreeC_neg ξ z, Freq.conjVec_conjVec]

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal FourierTransform Topology in
/-- For almost everywhere strongly measurable `f, g : ℝ³ → ℂ³` and every `m`,
`hsNormSq m (f + g) ≤ 2 * hsNormSq m f + 2 * hsNormSq m g`. Pointwise
`‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2`, and the integral of the right side splits. -/
theorem persistHs_add_le (m : ℕ) {f g : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (_hg : AEStronglyMeasurable g volume) :
    hsNormSq m (f + g) ≤ 2 * hsNormSq m f + 2 * hsNormSq m g := by
  unfold hsNormSq
  calc ∫⁻ ξ, ENNReal.ofReal (hsWeight m ξ) * ‖(f + g) ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ, (2 * (ENNReal.ofReal (hsWeight m ξ) * ‖f ξ‖ₑ ^ 2) +
          2 * (ENNReal.ofReal (hsWeight m ξ) * ‖g ξ‖ₑ ^ 2)) := by
        refine lintegral_mono fun ξ => ?_
        calc ENNReal.ofReal (hsWeight m ξ) * ‖(f + g) ξ‖ₑ ^ 2
            ≤ ENNReal.ofReal (hsWeight m ξ) * (2 * ‖f ξ‖ₑ ^ 2 + 2 * ‖g ξ‖ₑ ^ 2) := by
              gcongr
              exact enorm_add_sq_le_coef (f ξ) (g ξ)
          _ = _ := by ring
    _ = 2 * (∫⁻ ξ, ENNReal.ofReal (hsWeight m ξ) * ‖f ξ‖ₑ ^ 2) +
          2 * (∫⁻ ξ, ENNReal.ofReal (hsWeight m ξ) * ‖g ξ‖ₑ ^ 2) := by
        rw [lintegral_add_left' ((hsIntegrand_aemeasurable m hf).const_mul 2),
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]

end Breakdown.SmoothFlow

namespace Breakdown.SmoothFlow

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal FourierTransform Topology in
/-- For every `ξ` in `ℝ³`, the map `z ↦ divFreeC ξ z` on `ℂ³`, with
`divFreeC ξ z = z - ((‖ξ‖ ^ 2)⁻¹ * ∑ i, ξ i * z i) • freqVec ξ`, is continuous. -/
theorem continuous_divFreeC (ξ : Space) : Continuous (divFreeC ξ) := by
  unfold divFreeC
  fun_prop

end Breakdown.SmoothFlow

namespace Breakdown.SmoothFlow

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal FourierTransform Topology

/-- For `f : ℝ³ → ℂ³`, `gradFreqL1Norm f ≤ ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ 1) * ‖f ξ‖ₑ`. -/
theorem gradFreqL1Norm_le_weighted (f : Space → Coef) :
    gradFreqL1Norm f ≤ ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ 1) * ‖f ξ‖ₑ := by
  refine lintegral_mono fun ξ => ?_
  gcongr
  rw [pow_one]
  exact le_add_of_nonneg_left zero_le_one

/-- The Cauchy–Schwarz inequality for the convolution: for almost everywhere strongly measurable `u`,
`v : ℝ³ → ℂ` and every `ξ`,
`‖convC u v ξ‖ₑ ≤ (∫⁻ η, ‖u η‖ₑ ^ 2) ^ (1/2) * (∫⁻ η, ‖v η‖ₑ ^ 2) ^ (1/2)`. -/
theorem enorm_convC_le (u v : Space → ℂ) (hu : AEStronglyMeasurable u volume)
    (hv : AEStronglyMeasurable v volume) (ξ : Space) :
    ‖convC u v ξ‖ₑ ≤ (∫⁻ η, ‖u η‖ₑ ^ 2) ^ (1 / (2 : ℝ)) * (∫⁻ η, ‖v η‖ₑ ^ 2) ^ (1 / (2 : ℝ)) := by
  have hv' : AEStronglyMeasurable (fun η => v (ξ - η)) volume :=
    hv.comp_measurePreserving (Measure.measurePreserving_sub_left volume ξ)
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Space)
    Real.HolderConjugate.two_two hu.eNorm hv'.eNorm
  simp only [ENNReal.rpow_two, Pi.mul_apply] at hH
  calc ‖convC u v ξ‖ₑ ≤ ∫⁻ η, ‖u η * v (ξ - η)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ η, ‖u η‖ₑ * ‖v (ξ - η)‖ₑ := by simp only [eNorm_mul]
    _ ≤ (∫⁻ η, ‖u η‖ₑ ^ 2) ^ (1 / (2 : ℝ)) * (∫⁻ η, ‖v (ξ - η)‖ₑ ^ 2) ^ (1 / (2 : ℝ)) := hH
    _ = _ := by rw [MeasureTheory.lintegral_sub_left_eq_self (fun η => ‖v η‖ₑ ^ 2) ξ]

/-- For an almost everywhere strongly measurable `g : ℝ³ → ℂ³`,
`eLpNorm g 2 volume = hsNormSq 0 g ^ (1 / 2)`. -/
theorem eLpNorm_two_eq_hs {g : Space → Coef} (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume = hsNormSq 0 g ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat, hsNormSq, hsWeight, pow_zero, ENNReal.ofReal_one, one_mul,
    ENNReal.rpow_two]

end

end Breakdown.SmoothFlow
