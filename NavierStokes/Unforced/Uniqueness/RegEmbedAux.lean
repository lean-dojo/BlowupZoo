/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import NavierStokes.Unforced.FreqTr.StatementsBilinFormula
public import NavierStokes.Unforced.FreqTr.FreqTrL1
public import PDE.Analysis.Complex.Definitions

/-!
# The inverse Fourier transform of a symbol with all moments

For a symbol `g` with all moments, the inverse Fourier integral `𝓕⁻¹g` is smooth, and
`∂ₖ 𝓕⁻¹g = 𝓕⁻¹(2πi ξₖ g)`. Here `g` has all moments if it is measurable with `∫ |ξ|ⁿ |g(ξ)| dξ`
finite for every `n`, and the smoothness is
`Breakdown.SmoothFlow.Internal.RegEmbed.contDiff_freqTrInv`. Further lemmas show that `𝓕⁻¹g` is real
when `g(-ξ)` is the conjugate of `g(ξ)`, that it is divergence-free for a solenoidal symbol, and
that its real part is square integrable for `g` integrable and square integrable.
`NavierStokes.Unforced.Uniqueness.RegEmbed` uses them.

## Motivation

The physical field of a solution on the Fourier side is an inverse Fourier integral. This module
collects what the integral gives: derivatives, smoothness, reality, zero divergence and square
integrability. It serves the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

A symbol `g` has all moments if `∫ |ξ|ⁿ |g(ξ)| dξ` is finite for every `n`; a symbol with every
`Hᵐ` norm finite has them. Differentiation under the integral gives
`∂ₖ 𝓕⁻¹g = 𝓕⁻¹(2πi ξₖ g)`, and the multiplied symbol again has all moments, so `𝓕⁻¹g` is smooth.
If `g(-ξ)` is the conjugate of `g(ξ)`, then `𝓕⁻¹g` is real. If `ξ · f(ξ) = 0`, the divergence of
`𝓕⁻¹f` vanishes. For an integrable and square integrable `g` the integral agrees almost
everywhere with the inverse Fourier transform on `L²`, so `𝓕⁻¹g` is square integrable.

## Main results

All names are in the namespace `Breakdown.SmoothFlow.Internal.RegEmbed`.

* **definition** `Breakdown.SmoothFlow.Internal.RegEmbed.dmul`,
  `Breakdown.SmoothFlow.Internal.RegEmbed.HasMoments`: the symbol `2πi ξₖ g(ξ)`, and the
  property that `g` is measurable with `∫ |ξ|ⁿ |g| dξ` finite for every `n`.
* **general lemma** `Breakdown.SmoothFlow.Internal.RegEmbed.hasMoments_of`: a measurable symbol with
  every `Hᵐ` norm finite has all moments.
* **general lemma** `Breakdown.SmoothFlow.Internal.RegEmbed.fderiv_freqTrInv`: if `g` and `|ξ| |g|`
  are integrable, `𝓕⁻¹g` is differentiable and `∂ₖ 𝓕⁻¹g = 𝓕⁻¹(2πi ξₖ g)`.
* **general lemma** `Breakdown.SmoothFlow.Internal.RegEmbed.contDiff_freqTrInv`: `𝓕⁻¹g` is smooth
  when `g` has all moments.
* **general lemma** `Breakdown.SmoothFlow.Internal.RegEmbed.conjVec_freqTrInv`: if `g` is integrable
  and `g(-ξ)` is the conjugate of `g(ξ)`, then `𝓕⁻¹g(x)` is its own conjugate.
* **general lemma** `Breakdown.SmoothFlow.Internal.RegEmbed.sum_freqTrInv_dmul`: for a solenoidal
  symbol `f` with all moments, `∑ᵢ 𝓕⁻¹(2πi ξᵢ f)ᵢ = 0` at every point.
* **general lemma** `Breakdown.SmoothFlow.Internal.RegEmbed.freqTrInv_ae`,
  `Breakdown.SmoothFlow.Internal.RegEmbed.memLp_realVec_freqTrInv`: for `g` integrable and square
  integrable, `𝓕⁻¹g` equals almost everywhere the inverse Fourier transform of `g` on `L²`, and
  its real part is square integrable.
* And 16 further lemmas on conjugation, on the multiplied symbol and on integrability.

## Relations

Uses `NavierStokes.Unforced.FreqTr.FreqTrL1` and `NavierStokes.Unforced.Uniqueness.RegToolkit`.
Used by `NavierStokes.Unforced.Uniqueness.RegEmbed` and
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxDivFree`, and by modules of other folders, among
them `NavierStokes.Unforced.CertTorus.PressureGradL2OfWiener`,
`NavierStokes.Unforced.CertTorus.BilinSymbol`, `NavierStokes.Unforced.FracCert.FreeNice` and
`NavierStokes.Unforced.FracCert.WeakRegular`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow.Internal.RegEmbed

open Breakdown.Freq

def dmul (k : Fin 3) (g : Space → Coef) : Space → Coef :=
  fun ξ => (2 * (π : ℂ) * Complex.I * ((ξ k : ℝ) : ℂ)) • g ξ

theorem norm_dmul_le (k : Fin 3) (g : Space → Coef) (ξ : Space) :
    ‖dmul k g ξ‖ ≤ 2 * π * ‖ξ‖ * ‖g ξ‖ := by
  unfold dmul
  rw [norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Complex.norm_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pi_pos, mul_one]
  gcongr
  exact coord_abs_le ξ k

def HasMoments (g : Space → Coef) : Prop :=
  AEStronglyMeasurable g volume ∧ ∀ n : ℕ, Integrable (fun ξ : Space => ‖ξ‖ ^ n * ‖g ξ‖) volume

/-- A symbol `f` that is measurable up to a null set with every `Hᵐ` norm finite has all moments
(`HasMoments f`). That is, `|ξ|ⁿ |f(ξ)|` is integrable for every `n`. -/
theorem hasMoments_of {f : Space → Coef} (hm : AEStronglyMeasurable f volume)
    (hf : ∀ m, hsNormSq m f < ⊤) : HasMoments f := by
  refine ⟨hm, fun n => ?_⟩
  obtain ⟨C, hC⟩ := weightedFreqL1_le n
  refine ⟨(continuous_norm.pow n).aestronglyMeasurable.mul hm.norm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h1 : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ n) * ‖f ξ‖ₑ < ⊤ :=
    (hC f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf (n + 2)).ne))
  refine lt_of_le_of_lt (lintegral_mono fun ξ => ?_) h1
  rw [eNorm_mul, eNorm_eq_ofReal (by positivity), eNorm_norm]
  gcongr
  linarith [norm_nonneg ξ]

theorem HasMoments.integrable {g : Space → Coef} (h : HasMoments g) : Integrable g volume := by
  have := h.2 0
  simp only [pow_zero, one_mul] at this
  exact (integrable_norm_iff h.1).1 this

theorem HasMoments.integrable_one {g : Space → Coef} (h : HasMoments g) :
    Integrable (fun ξ : Space => ‖ξ‖ * ‖g ξ‖) volume := by
  simpa using h.2 1

theorem hasMoments_dmul {g : Space → Coef} (h : HasMoments g) (k : Fin 3) :
    HasMoments (dmul k g) := by
  have hc : Continuous fun ξ : Space => (2 * (π : ℂ) * Complex.I * ((ξ k : ℝ) : ℂ)) := by fun_prop
  have hm : AEStronglyMeasurable (dmul k g) volume := hc.aestronglyMeasurable.smul h.1
  refine ⟨hm, fun n => ?_⟩
  refine ((h.2 (n + 1)).const_mul (2 * π)).mono'
    ((continuous_norm.pow n).aestronglyMeasurable.mul hm.norm) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖ξ‖ ^ n * ‖dmul k g ξ‖ ≤ ‖ξ‖ ^ n * (2 * π * ‖ξ‖ * ‖g ξ‖) := by
        gcongr
        exact norm_dmul_le k g ξ
    _ = 2 * π * (‖ξ‖ ^ (n + 1) * ‖g ξ‖) := by ring

/-- If `g` and `|ξ| |g|` are integrable, `𝓕⁻¹g` is differentiable and `∂ₖ 𝓕⁻¹g = 𝓕⁻¹(2πi ξₖ g)`. -/
theorem fderiv_freqTrInv {g : Space → Coef} (h0 : Integrable g volume)
    (h1 : Integrable (fun v : Space => ‖v‖ * ‖g v‖) volume) (x : Space) (k : Fin 3) :
    HasFDerivAt (𝓕⁻ g) (fderiv ℝ (𝓕⁻ g) x) x ∧
      fderiv ℝ (𝓕⁻ g) x (unitVector k) = 𝓕⁻ (dmul k g) x := by
  have e1 : 𝓕⁻ g = 𝓕 (fun v => g (-v)) := Real.fourierInv_eq_fourier_comp_neg g
  have h0' : Integrable (fun v : Space => g (-v)) volume := h0.comp_neg
  have h1' : Integrable (fun v : Space => ‖v‖ * ‖g (-v)‖) volume := by
    simpa [norm_neg] using h1.comp_neg
  have hd := Real.hasFDerivAt_fourier h0' h1' x
  rw [e1]
  refine ⟨hd.differentiableAt.hasFDerivAt, ?_⟩
  have hint : Integrable (fun v : Space => 𝐞 (-inner ℝ v x) •
      VectorFourier.fourierSMulRight (innerSL ℝ) (fun v => g (-v)) v) volume := by
    rw [Real.fourierIntegral_convergent_iff]
    refine (h1'.const_mul (2 * π * ‖(innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)‖)).mono'
      h0'.1.fourierSMulRight (Eventually.of_forall fun v => ?_)
    have := VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) (fun v => g (-v)) v
    linarith
  rw [hd.fderiv, Real.fourier_eq, ContinuousLinearMap.integral_apply hint, Real.fourierInv_eq,
    ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [inner_neg_left, dmul, neg_neg, Circle.smul_def, _root_.smul_apply,
    VectorFourier.fourierSMulRight_apply]
  congr 1
  have hi : (innerSL ℝ (-v) (unitVector k) : ℝ) = -(v k) := by
    rw [innerSL_apply_apply, inner_neg_left, inner_unit]
  rw [hi]
  ext i
  simp [Complex.real_smul]
  ring

theorem conjVec_smul (c : ℂ) (z : Coef) : conjVec (c • z) = star c • conjVec z := by
  ext i
  simp [conjVec]

/-- If `g` is integrable and `g(-ξ)` is the conjugate of `g(ξ)`, then `𝓕⁻¹g(x)` is its own
conjugate. -/
theorem conjVec_freqTrInv {g : Space → Coef} (h0 : Integrable g volume)
    (hg : ∀ ξ, g (-ξ) = conjVec (g ξ)) (x : Space) : conjVec (𝓕⁻ g x) = 𝓕⁻ g x := by
  rw [Real.fourierInv_eq, ← ContinuousLinearMap.integral_comp_comm conjVec (Freq.integrable_char_smul h0 x)]
  rw [← integral_neg_eq_self (fun v : Space => 𝐞 (inner ℝ v x) • g v)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Circle.smul_def, conjVec_smul, Circle.star_addChar, inner_neg_left, hg]

theorem conjSym_dmul {g : Space → Coef} (hg : ∀ ξ, g (-ξ) = conjVec (g ξ)) (k : Fin 3) (ξ : Space) :
    dmul k g (-ξ) = conjVec (dmul k g ξ) := by
  simp only [dmul, hg, conjVec_smul, PiLp.neg_apply]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I]

/-- `𝓕⁻¹g` is smooth when `g` has all moments (`HasMoments g`), that is when `g` is measurable up to
a null set and `|ξ|ⁿ |g(ξ)|` is integrable for every `n`. -/
theorem contDiff_freqTrInv {g : Space → Coef} (h : HasMoments g) : ContDiff ℝ ∞ (𝓕⁻ g) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  refine Real.contDiff_fourier (N := ⊤) fun n _ => ?_
  simpa [norm_neg] using (h.2 n).comp_neg

theorem partialField_physField {f : Space → Coef} (h : HasMoments f) (k : Fin 3) :
    partialField (physField f) k = fun x => realVec (𝓕⁻ (dmul k f) x) := by
  funext x
  obtain ⟨hd, he⟩ := fderiv_freqTrInv h.integrable h.integrable_one x k
  have : HasFDerivAt (physField f) (realVec.comp (fderiv ℝ (𝓕⁻ f) x)) x :=
    realVec.hasFDerivAt.comp x hd
  simp only [partialField, this.fderiv, ContinuousLinearMap.comp_apply, he]

/-- For a solenoidal symbol `f` with all moments, `∑ᵢ 𝓕⁻¹(2πi ξᵢ f)ᵢ = 0` at every point. -/
theorem sum_freqTrInv_dmul {f : Space → Coef} (h : HasMoments f) (hs : IsSolenoidalSymbol f)
    (x : Space) : ∑ i : Fin 3, 𝓕⁻ (dmul i f) x i = 0 := by
  have hint : ∀ i : Fin 3, Integrable (fun v : Space => 𝐞 (inner ℝ v x) • dmul i f v) volume :=
    fun i => Freq.integrable_char_smul (hasMoments_dmul h i).integrable x
  have e : ∀ i : Fin 3, 𝓕⁻ (dmul i f) x i =
      ∫ v, (EuclideanSpace.proj i : Coef →L[ℂ] ℂ) (𝐞 (inner ℝ v x) • dmul i f v) := by
    intro i
    rw [Real.fourierInv_eq]
    exact ((EuclideanSpace.proj i : Coef →L[ℂ] ℂ).integral_comp_comm (hint i)).symm
  simp_rw [e]
  rw [← integral_finsetSum _ (fun i _ =>
    ((EuclideanSpace.proj i : Coef →L[ℂ] ℂ).integrable_comp (hint i)))]
  refine (integral_congr_ae (Eventually.of_forall fun v => ?_)).trans (integral_zero _ _)
  have h1 := (hs v).1
  simp only [EuclideanSpace.proj, PiLp.proj_apply, Circle.smul_def, dmul, PiLp.smul_apply, smul_eq_mul]
  calc ∑ i : Fin 3, ((𝐞 (inner ℝ v x) : Circle) : ℂ) * (2 * (π : ℂ) * Complex.I * ((v i : ℝ) : ℂ) * f v i)
      = ((𝐞 (inner ℝ v x) : Circle) : ℂ) * (2 * (π : ℂ) * Complex.I) * ∑ i, ((v i : ℝ) : ℂ) * f v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h1, mul_zero]

theorem memLp_two_of_le {g f : Space → Coef} (hg : AEStronglyMeasurable g volume) (m : ℕ) (c : ℝ)
    (hb : ∀ ξ, ‖g ξ‖ₑ ^ 2 ≤ ENNReal.ofReal c * (ENNReal.ofReal (hsWeight m ξ) * ‖f ξ‖ₑ ^ 2))
    (hf : hsNormSq m f < ⊤) : MemLp g 2 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine lt_of_le_of_lt (lintegral_mono hb) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

theorem memLp_self {f : Space → Coef} (hm : AEStronglyMeasurable f volume)
    (hf : ∀ m, hsNormSq m f < ⊤) : MemLp f 2 volume :=
  memLp_two_of_le hm 0 1 (fun ξ => by simp [hsWeight]) (hf 0)

theorem memLp_dmul {f : Space → Coef} (h : HasMoments f) (hf : ∀ m, hsNormSq m f < ⊤) (k : Fin 3) :
    MemLp (dmul k f) 2 volume := by
  refine memLp_two_of_le (hasMoments_dmul h k).1 1 (4 * π ^ 2) (fun ξ => ?_) (hf 1)
  calc ‖dmul k f ξ‖ₑ ^ 2 ≤ (ENNReal.ofReal (2 * π * ‖ξ‖) * ‖f ξ‖ₑ) ^ 2 := by
        gcongr
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (norm_dmul_le k f ξ)
    _ = ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2) * ‖f ξ‖ₑ ^ 2 := by
        rw [mul_pow, ENNReal.ofReal_pow (by positivity)]
    _ ≤ ENNReal.ofReal (4 * π ^ 2) * (ENNReal.ofReal (hsWeight 1 ξ) * ‖f ξ‖ₑ ^ 2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        simp only [hsWeight, pow_one]
        nlinarith [sq_nonneg ‖ξ‖, pi_pos, sq_nonneg π]

theorem freqTrInv_ae {g : Space → Coef} (h1 : Integrable g volume) (h2 : MemLp g 2 volume) :
    (𝓕⁻ g) =ᵐ[volume] (freqTrL2.symm (toLpOrZero 2 g) : Space → Coef) :=
  (freqTrL1L2.2 g (memLp_one_iff_integrable.2 h1) h2).symm

theorem memLp_realVec_freqTrInv {g : Space → Coef} (h1 : Integrable g volume)
    (h2 : MemLp g 2 volume) : MemLp (fun x => realVec (𝓕⁻ g x)) 2 volume :=
  realVec.comp_memLp' ((Lp.memLp _).ae_eq (freqTrInv_ae h1 h2).symm)

end Breakdown.SmoothFlow.Internal.RegEmbed
