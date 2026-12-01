/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegPhysAuxBasic
public import PDE.Analysis.Complex.Definitions

/-!
# Derivatives in space of an inverse Fourier transform

If `f` and `|ξ| f` are integrable, the inverse Fourier integral `𝓕⁻¹f(x) = ∫ e^{2πi x·ξ} f(ξ) dξ`
can be differentiated under the integral sign. `Breakdown.SmoothFlow.fderiv_physField_apply` says so
for the physical field: if `f` is integrable for `(1 + |ξ|) dξ`, the derivative at `x` in the
direction `h` is the physical field of `2πi (ξ · h) f` at `x`. The Laplacian, the divergence and the
gradient of a scalar follow (`Breakdown.SmoothFlow.sumSecondPartialsAt_physField`,
`Breakdown.SmoothFlow.divergenceAt_physField`, `Breakdown.SmoothFlow.gradientAt_physScalar`).
`NavierStokes.Unforced.Uniqueness.RegPhysAux` uses these three, and so does
`NavierStokes.Unforced.CertTorus.WienerSolution`.

## Motivation

The terms of the Navier–Stokes equations are derivatives in space of the physical field. This
module computes them on the Fourier side: the gradient, the Laplacian, the divergence, and the
gradient of a scalar. It serves the regularity step of the chain from a profile to the breakdown
on `ℝ³` (question `unforced`), and the fractional and certificate folders reuse it.

## The idea

If `f` and `|ξ| f` are integrable, the inverse Fourier integral `𝓕⁻¹f(x) = ∫ e^{2πi x·ξ} f(ξ) dξ`
can be differentiated under the integral: the derivative in the direction `h` is the inverse
Fourier transform of `2πi (ξ · h) f`. The proof uses the theorem of Mathlib on the derivative
of a Fourier integral. Applying it twice gives the Laplacian, with the symbol `-4π² |ξ|² f`.
The divergence has the symbol `2πi ξ · f(ξ)`, which vanishes for a solenoidal symbol. For a
scalar symbol `g` the gradient has the vector symbol `2πi g(ξ) ξ`.

## Main results

* **general lemma** `Breakdown.SmoothFlow.fderiv_freqTrInv_apply`: if `f` is integrable for
  `(1 + |ξ|) dξ`, then `𝓕⁻¹f` is differentiable and its derivative in the direction `h` is
  `𝓕⁻¹(2πi (ξ · h) f)`.
* **general lemma** `Breakdown.SmoothFlow.fderiv_physField_apply`: the same for the physical field.
* **general lemma** `Breakdown.SmoothFlow.sumSecondPartialsAt_physField`: if `f` is integrable for
  `(1 + |ξ|)² dξ`, the Laplacian of the physical field of `f` is the physical field of
  `-4π² |ξ|² f`.
* **general lemma** `Breakdown.SmoothFlow.gradientAt_physScalar`: if `g` and `g(ξ) ξ` are
  integrable, the gradient of the physical scalar of `g` is the physical field of `2πi g(ξ) ξ`.
* **general lemma** `Breakdown.SmoothFlow.divergenceAt_physField`: if `f` is integrable for
  `(1 + |ξ|) dξ` and `ξ · f(ξ) = 0` for every `ξ`, the physical field of `f` is divergence-free.
* **general lemma** `Breakdown.SmoothFlow.Internal.hasFDerivAt_freqTrInv`: the derivative of `𝓕⁻¹f`
  as a Fourier integral, for `f` and `|ξ| f` integrable with values in a complex normed space.
* **general lemma** `Breakdown.SmoothFlow.Internal.integrable_pow_mul_of_weight`: if `f` is
  integrable for `(1 + |ξ|)ᵏ dξ` and `n ≤ k`, then `|ξ|ⁿ |f|` is integrable.
* And 13 further lemmas on integrability and on coordinates.
* **general lemma** `Breakdown.continuous_inverseTransform_of`, `Breakdown.pair_scalar`, in the last
  section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

Uses `NavierStokes.Unforced.Uniqueness.RegPhysAuxBasic`. Used by
`NavierStokes.Unforced.Uniqueness.RegPhysAuxProduct` and
`NavierStokes.Unforced.Uniqueness.RegPhysAux`, and by ten modules of other folders, among them
`NavierStokes.Unforced.CertTorus.PressureGradL2OfWiener`,
`NavierStokes.Unforced.Frac.RegPowerPhysPower`, `NavierStokes.Unforced.FracCert.FreeNice` and
`NavierStokes.Unforced.FracCert.ProfileSymbolEquation`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

namespace Internal

theorem integrable_weight_smul {f : Space → Coef} {k : ℕ} (hf : MemLp f 1 (weightL1Measure k)) :
    Integrable (fun ξ : Space => ((1 + ‖ξ‖) ^ k) • f ξ) := by
  have hw : Measurable (fun ξ : Space => ENNReal.ofReal ((1 + ‖ξ‖) ^ k)) := by fun_prop
  have h1 : Integrable f (weightL1Measure k) := memLp_one_iff_integrable.1 hf
  rw [weightL1Measure, integrable_withDensity_iff_integrable_smul' hw
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  refine h1.congr (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem aestronglyMeasurable_of_weight {f : Space → Coef} {k : ℕ}
    (hf : MemLp f 1 (weightL1Measure k)) : AEStronglyMeasurable f volume := by
  have h := (integrable_weight_smul hf).aestronglyMeasurable
  have hc : Continuous (fun ξ : Space => ((1 + ‖ξ‖) ^ k)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun ξ => by positivity)
  refine (hc.aestronglyMeasurable.smul h).congr (Eventually.of_forall fun ξ => ?_)
  show ((1 + ‖ξ‖) ^ k)⁻¹ • ((1 + ‖ξ‖) ^ k • f ξ) = f ξ
  rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- If `f` is integrable for `(1 + |ξ|)ᵏ dξ` and `n ≤ k`, then `|ξ|ⁿ |f|` is integrable. -/
theorem integrable_pow_mul_of_weight {f : Space → Coef} {k : ℕ}
    (hf : MemLp f 1 (weightL1Measure k)) {n : ℕ} (hn : n ≤ k) :
    Integrable (fun ξ : Space => ‖ξ‖ ^ n * ‖f ξ‖) := by
  have h := (integrable_weight_smul hf).norm
  refine h.mono' ((continuous_norm.pow n).aestronglyMeasurable.mul
    (aestronglyMeasurable_of_weight hf).norm) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖ξ‖ ^ n ≤ (1 + ‖ξ‖) ^ n := by gcongr; linarith
    _ ≤ (1 + ‖ξ‖) ^ k := pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) hn

theorem toLinearMap₁₂_neg_innerSL :
    (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂ = -innerₗ Space := by
  ext v w
  simp

theorem freqTrInv_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Space → E) (x : Space) :
    𝓕⁻ f x = VectorFourier.fourierIntegral 𝐞 volume
      (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂ f x := by
  rw [toLinearMap₁₂_neg_innerSL]
  rfl

theorem freqTrSMulRight_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Space → E) (v h : Space) :
    VectorFourier.fourierSMulRight (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ) f v h =
      (2 * (π : ℂ) * Complex.I * ((inner ℝ v h : ℝ) : ℂ)) • f v := by
  rw [VectorFourier.fourierSMulRight_apply]
  simp only [neg_apply]
  rw [innerSL_apply_apply, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

theorem integrable_freqTrSMulRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space → E} (hf : Integrable f) (hf' : Integrable (fun v : Space => ‖v‖ * ‖f v‖)) :
    Integrable (fun v => VectorFourier.fourierSMulRight
      (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ) f v) := by
  refine (hf'.const_mul (2 * π * ‖(-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖)).mono'
    hf.1.fourierSMulRight (Eventually.of_forall fun v => ?_)
  exact (VectorFourier.norm_fourierSMulRight_le _ f v).trans (le_of_eq (by ring))

theorem integrable_symbol_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space → E} (hf : Integrable f) (hf' : Integrable (fun v : Space => ‖v‖ * ‖f v‖))
    (h : Space) :
    Integrable (fun ξ => (2 * (π : ℂ) * Complex.I * ((inner ℝ ξ h : ℝ) : ℂ)) • f ξ) := by
  have := (ContinuousLinearMap.apply ℝ E h).integrable_comp (integrable_freqTrSMulRight hf hf')
  refine this.congr (Eventually.of_forall fun v => ?_)
  exact freqTrSMulRight_apply_eq f v h

/-- The derivative of `𝓕⁻¹f` as a Fourier integral, for `f` and `|ξ| f` integrable with values in a
complex normed space. -/
theorem hasFDerivAt_freqTrInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space → E} (hf : Integrable f) (hf' : Integrable (fun v : Space => ‖v‖ * ‖f v‖))
    (x : Space) :
    HasFDerivAt (𝓕⁻ f) (VectorFourier.fourierIntegral 𝐞 volume
      (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂
      (VectorFourier.fourierSMulRight (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ) f) x) x := by
  have : 𝓕⁻ f = VectorFourier.fourierIntegral 𝐞 volume
      (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂ f :=
    funext fun y => freqTrInv_eq_integral f y
  rw [this]
  exact VectorFourier.hasFDerivAt_fourierIntegral _ hf hf' x

theorem freqTrIntegral_smulRight_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space → E} (hf : Integrable f) (hf' : Integrable (fun v : Space => ‖v‖ * ‖f v‖))
    (x h : Space) :
    VectorFourier.fourierIntegral 𝐞 volume
      (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂
      (VectorFourier.fourierSMulRight (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ) f) x h =
      𝓕⁻ (fun ξ => (2 * (π : ℂ) * Complex.I * ((inner ℝ ξ h : ℝ) : ℂ)) • f ξ) x := by
  rw [VectorFourier.fourierIntegral_continuousLinearMap_apply continuous_fourierChar
    (integrable_freqTrSMulRight hf hf'), freqTrInv_eq_integral]
  congr 1
  funext v
  exact freqTrSMulRight_apply_eq f v h

theorem integrable_freqTr_integrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space → E} (hf : Integrable f) (x : Space) :
    Integrable (fun v => 𝐞 (-((-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂ v x)) • f v) :=
  (VectorFourier.fourierIntegral_convergent_iff continuous_fourierChar
    (by apply (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).continuous₂ :
      Continuous (fun p : Space × Space =>
        (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂ p.1 p.2)) x).2 hf

end Internal

open Internal in
/-- If `f` is integrable for `(1 + |ξ|) dξ`, then `𝓕⁻¹f` is differentiable and its derivative in the
direction `h` is `𝓕⁻¹(2πi (ξ · h) f)`. -/
theorem fderiv_freqTrInv_apply {f : Space → Coef} (hf : MemLp f 1 (weightL1Measure 1)) (x : Space) :
    DifferentiableAt ℝ (𝓕⁻ f) x ∧ ∀ h : Space, fderiv ℝ (𝓕⁻ f) x h =
      𝓕⁻ (fun ξ => (2 * (π : ℂ) * Complex.I * ((inner ℝ ξ h : ℝ) : ℂ)) • f ξ) x := by
  have h0 := Breakdown.SmoothFlow.integrable_of_memLp_weight hf
  have h1 : Integrable (fun v : Space => ‖v‖ * ‖f v‖) := by
    simpa using integrable_pow_mul_of_weight hf (le_refl 1)
  have hd := hasFDerivAt_freqTrInv h0 h1 x
  exact ⟨hd.differentiableAt, fun h => by rw [hd.fderiv]; exact freqTrIntegral_smulRight_apply h0 h1 x h⟩

/-- If `f` is integrable for `(1 + |ξ|) dξ`, the derivative of the physical field of `f` in the
direction `h` is the physical field of `2πi (ξ · h) f`. -/
theorem fderiv_physField_apply {f : Space → Coef} (hf : MemLp f 1 (weightL1Measure 1)) (x h : Space) :
    fderiv ℝ (physField f) x h =
      physField (fun ξ => (2 * (π : ℂ) * Complex.I * ((inner ℝ ξ h : ℝ) : ℂ)) • f ξ) x := by
  obtain ⟨hd, he⟩ := fderiv_freqTrInv_apply hf x
  have hc := realVec.hasFDerivAt.comp x hd.hasFDerivAt
  show fderiv ℝ (realVec ∘ 𝓕⁻ f) x h =
    realVec (𝓕⁻ (fun ξ => (2 * (π : ℂ) * Complex.I * ((inner ℝ ξ h : ℝ) : ℂ)) • f ξ) x)
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, he h]

open Internal in
/-- If `f` is integrable for `(1 + |ξ|)² dξ`, the Laplacian of the physical field of `f` is the
physical field of `-4π² |ξ|² f`. -/
theorem sumSecondPartialsAt_physField {f : Space → Coef} (hf : MemLp f 1 (weightL1Measure 2)) (x : Space) :
    sumSecondPartialsAt (physField f) x = physField (sspSymbol f) x := by
  have hmeas := aestronglyMeasurable_of_weight hf
  have hpow : ∀ n : ℕ, (n : ℕ∞) ≤ (2 : ℕ∞) → Integrable (fun v : Space => ‖v‖ ^ n * ‖f v‖) :=
    fun n hn => integrable_pow_mul_of_weight hf (by exact_mod_cast hn)
  have hF : 𝓕⁻ f = VectorFourier.fourierIntegral 𝐞 volume
      (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂ f :=
    funext fun y => freqTrInv_eq_integral f y
  have hcd := VectorFourier.contDiff_fourierIntegral (μ := volume)
    (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ) (N := 2) hpow
  rw [← hF] at hcd
  have hit : iteratedFDeriv ℝ 2 (𝓕⁻ f) x = VectorFourier.fourierIntegral 𝐞 volume
      (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂
      (fun v => VectorFourier.fourierPowSMulRight
        (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ) f v 2) x := by
    rw [hF, VectorFourier.iteratedFDeriv_fourierIntegral _ hpow hmeas le_rfl]
  have hcomp : iteratedFDeriv ℝ 2 (realVec ∘ 𝓕⁻ f) x =
      realVec.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 (𝓕⁻ f) x) :=
    realVec.iteratedFDeriv_comp_left hcd.contDiffAt (by exact_mod_cast le_rfl)
  have hint := VectorFourier.integrable_fourierPowSMulRight (μ := volume)
    (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ) (hpow 2 le_rfl) hmeas
  have hphys : physField f = realVec ∘ 𝓕⁻ f := rfl
  unfold sumSecondPartialsAt
  rw [hphys, hcomp]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rw [← map_sum, hit]
  show realVec _ = realVec (𝓕⁻ (sspSymbol f) x)
  congr 1
  simp_rw [VectorFourier.fourierIntegral_continuousMultilinearMap_apply continuous_fourierChar hint]
  rw [freqTrInv_eq_integral]
  simp only [VectorFourier.fourierIntegral]
  rw [← integral_finsetSum _ (fun i _ => integrable_freqTr_integrand
    (f := fun v => VectorFourier.fourierPowSMulRight (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ) f v 2
      ![unitVector i, unitVector i])
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space) Coef
      ![unitVector i, unitVector i]).integrable_comp hint) x)]
  congr 1
  funext v
  rw [← Finset.smul_sum]
  congr 1
  simp only [VectorFourier.fourierPowSMulRight_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_apply]
  have hs : ∀ i : Fin 3, (-(2 * (π : ℂ) * Complex.I)) ^ 2 •
      (-((innerSL ℝ) v) (unitVector i) * -((innerSL ℝ) v) (unitVector i)) • f v =
      (-(4 * (π : ℂ) ^ 2) * (((inner ℝ v (unitVector i) * inner ℝ v (unitVector i)) : ℝ) : ℂ)) •
        f v := by
    intro i
    rw [innerSL_apply_apply, neg_mul_neg, ← Complex.coe_smul, smul_smul]
    congr 1
    linear_combination (4 * (π : ℂ) ^ 2 *
      (((inner ℝ v (unitVector i) * inner ℝ v (unitVector i)) : ℝ) : ℂ)) * Complex.I_sq
  rw [Finset.sum_congr rfl (fun i _ => hs i), ← Finset.sum_smul, ← Finset.mul_sum,
    ← Complex.ofReal_sum, sum_sq_inner, sspSymbol]
  congr 1
  push_cast
  ring

open Internal in
/-- If `g` and `g(ξ) ξ` are integrable, the gradient of the physical scalar of `g` is the physical
field of `2πi g(ξ) ξ`. -/
theorem gradientAt_physScalar {g : Space → ℂ} (hg : Integrable g)
    (hg1 : Integrable (fun ξ => g ξ • freqVec ξ)) (x : Space) :
    gradientAt (physScalar g) x =
      physField (fun ξ => (2 * (π : ℂ) * Complex.I * g ξ) • freqVec ξ) x := by
  have h1 : Integrable (fun v : Space => ‖v‖ * ‖g v‖) := by
    refine hg1.norm.congr (Eventually.of_forall fun ξ => ?_)
    simp only [norm_smul, Freq.norm_freqVec, mul_comm]
  have hF : Integrable (fun ξ => (2 * (π : ℂ) * Complex.I * g ξ) • freqVec ξ) :=
    (hg1.smul (2 * (π : ℂ) * Complex.I)).congr
      (Eventually.of_forall fun ξ => by simp only [Pi.smul_apply, smul_smul])
  have hd := hasFDerivAt_freqTrInv hg h1 x
  have hc := Complex.reCLM.hasFDerivAt.comp x hd
  have hfd : ∀ h, fderiv ℝ (physScalar g) x h =
      (𝓕⁻ (fun ξ => (2 * (π : ℂ) * Complex.I * ((inner ℝ ξ h : ℝ) : ℂ)) • g ξ) x).re := by
    intro h
    have hp : physScalar g = Complex.reCLM ∘ 𝓕⁻ g := by
      funext y
      simp [physScalar]
    rw [hp, hc.fderiv, ContinuousLinearMap.comp_apply, freqTrIntegral_smulRight_apply hg h1 x h,
      Complex.reCLM_apply]
  unfold gradientAt
  simp_rw [hfd]
  ext j
  rw [sum_unit_apply]
  rw [show ∀ F : Space → Coef, (physField F x) j = (𝓕⁻ F x j).re from fun F => rfl,
    Freq.freqTrInv_coord hF x j]
  refine congrArg Complex.re (congrArg (fun F : Space → ℂ => 𝓕⁻ F x) (funext fun ξ => ?_))
  simp [freqVec, complexifyVec, inner_unit]
  ring

open Internal in
/-- If `f` is integrable for `(1 + |ξ|) dξ` and `ξ · f(ξ) = 0` for every `ξ`, the physical field of
`f` is divergence-free. -/
theorem divergenceAt_physField {f : Space → Coef} (hf : MemLp f 1 (weightL1Measure 1))
    (hdiv : ∀ ξ, ∑ i, ((ξ i : ℝ) : ℂ) * f ξ i = 0) (x : Space) :
    divergenceAt (physField f) x = 0 := by
  have h0 := Breakdown.SmoothFlow.integrable_of_memLp_weight hf
  have h1 : Integrable (fun v : Space => ‖v‖ * ‖f v‖) := by
    simpa using integrable_pow_mul_of_weight hf (le_refl 1)
  have hc : ∀ i : Fin 3, (physField (fun ξ => (2 * (π : ℂ) * Complex.I *
      ((inner ℝ ξ (unitVector i) : ℝ) : ℂ)) • f ξ) x) i =
      (𝓕⁻ (fun ξ => (2 * (π : ℂ) * Complex.I * ((ξ i : ℝ) : ℂ)) * f ξ i) x).re := by
    intro i
    rw [show ∀ F : Space → Coef, (physField F x) i = (𝓕⁻ F x i).re from fun F => rfl,
      Freq.freqTrInv_coord (integrable_symbol_smul h0 h1 _) x i]
    simp only [inner_unit, PiLp.smul_apply, smul_eq_mul]
  have hi : ∀ i : Fin 3,
      Integrable (fun ξ => (2 * (π : ℂ) * Complex.I * ((ξ i : ℝ) : ℂ)) * f ξ i) := by
    intro i
    have := (EuclideanSpace.proj (𝕜 := ℂ) i).integrable_comp
      (integrable_symbol_smul h0 h1 (unitVector i))
    refine this.congr (Eventually.of_forall fun ξ => ?_)
    simp [inner_unit]
  have hz : ∀ ξ : Space, ∑ i : Fin 3, (2 * (π : ℂ) * Complex.I * ((ξ i : ℝ) : ℂ)) * f ξ i = 0 := by
    intro ξ
    calc ∑ i : Fin 3, (2 * (π : ℂ) * Complex.I * ((ξ i : ℝ) : ℂ)) * f ξ i
        = (2 * (π : ℂ) * Complex.I) * ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) * f ξ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hdiv ξ, mul_zero]
  unfold divergenceAt
  simp_rw [fderiv_physField_apply hf x, hc]
  rw [← Complex.re_sum]
  simp_rw [freqTrInv_eq_integral]
  simp only [VectorFourier.fourierIntegral]
  rw [← integral_finsetSum _ (fun i _ => integrable_freqTr_integrand (hi i) x)]
  simp_rw [← Finset.smul_sum, hz, smul_zero, integral_zero, Complex.zero_re]

end Breakdown.SmoothFlow

/-! ### Lemmas shared by several modules -/

namespace Breakdown

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform SchwartzMap ComplexConjugate

/-- For integrable `a, b : ℝ³ → ℂ`, `∫ x, 𝓕⁻ a x * b x = ∫ ξ, a ξ * 𝓕⁻ b ξ`: the inverse
Fourier transform can be moved from one factor to the other. It is a Fourier integral with
a symmetric pairing, to which the exchange formula of Mathlib applies. -/
theorem pair_scalar {a b : Space → ℂ} (ha : Integrable a) (hb : Integrable b) :
    ∫ x, 𝓕⁻ a x * b x = ∫ ξ, a ξ * 𝓕⁻ b ξ := by
  have hflip : ((-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂).flip =
      (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂ := by
    ext x y
    simp [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := 𝐞) (μ := volume) (ν := volume)
    (L := (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂) continuous_fourierChar
    (by apply (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).continuous₂ :
      Continuous (fun p : Space × Space =>
        (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂ p.1 p.2)) ha hb
  rw [hflip] at h
  simp only [smul_eq_mul] at h
  simp_rw [SmoothFlow.Internal.freqTrInv_eq_integral]
  exact h

/-- If `a : ℝ³ → ℂ` is integrable, then its inverse Fourier transform `𝓕⁻ a` is continuous. It
is a Fourier integral of an integrable function. -/
theorem continuous_inverseTransform_of {a : Space → ℂ} (ha : Integrable a) : Continuous (𝓕⁻ a) := by
  have : 𝓕⁻ a = VectorFourier.fourierIntegral 𝐞 volume
      (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂ a :=
    funext fun y => SmoothFlow.Internal.freqTrInv_eq_integral a y
  rw [this]
  exact VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by apply (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).continuous₂ :
      Continuous (fun p : Space × Space =>
        (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂ p.1 p.2)) ha

end

end Breakdown
