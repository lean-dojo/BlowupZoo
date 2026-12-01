/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import NavierStokes.Unforced.FreqTr.StatementsBilinFormula
public import NavierStokes.Unforced.Uniqueness.RegEmbedAux
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Complex.Numbers

/-!
# The physical field of a regular symbol, embedded in the space of the mild framework

The physical field of a regular symbol `f` is embedded in the Hilbert space `X` of the mild
framework as the function `2π |ξ| f(ξ)`. `Breakdown.SmoothFlow.coe_embedX_physField` says: if
`FieldOpRealized` holds and `f` is a measurable solenoidal symbol with every `Hᵐ` norm finite, then
`embedX (physField f)` equals `2π |ξ| f(ξ)` for almost every `ξ`.
`Breakdown.SmoothFlow.norm_embedX_physField_sq` gives the squared norm `4π² ‖f‖²_{Ḣ¹}`, which
`NavierStokes.Unforced.Uniqueness.RegGlue` uses to bound the `Ḣ¹` norm of a solution.

## Motivation

The regularity step compares a solution on the Fourier side with a mild solution in the Hilbert
space `X` of the mild framework. Which element of `X` belongs to the physical field of a symbol?
This module answers it. It serves the regularity step of the chain from a profile to the breakdown
on `ℝ³` (question `unforced`).

## The idea

`X` is a closed subspace of `L²(ℝ³; ℂ³)`, and a field `u` is embedded in it through the Fourier
transforms of its partial derivatives. Let `f` be a measurable solenoidal symbol with every
`Hᵐ` norm finite and `u` the real part of its inverse Fourier transform. Then `u` is smooth,
real, divergence-free, and `u` and its partial derivatives are square integrable. The Fourier
transform of `∂ₖu` is `2πi ξₖ f`. Combined with the multipliers `-i ξₖ / |ξ|` of the embedding,
this gives the element `2π |ξ| f(ξ)` of `X`, whose squared norm is `4π² ‖f‖²_{Ḣ¹}`.

## Main results

* **all** `Breakdown.SmoothFlow.isH1Field_physField`: for a measurable solenoidal symbol `f` with
  every `Hᵐ` norm finite, the physical field of `f` is smooth and divergence-free, and it and its
  first partial derivatives are square integrable.
* **all** `Breakdown.SmoothFlow.coe_embedX_physField`: under the same hypotheses, and if the
  multiplier operators of the Fourier realization are realized (`FieldOpRealized`), the embedded
  physical field equals `2π |ξ| f(ξ)` for almost every `ξ`.
* **all** `Breakdown.SmoothFlow.norm_embedX_physField_sq`: under the same hypotheses the squared
  norm of the embedded physical field is `4π² ‖f‖²_{Ḣ¹}`.

## Relations

Uses the lemmas on the inverse Fourier transform of `NavierStokes.Unforced.Uniqueness.RegEmbedAux`
and the definitions `Breakdown.Freq.embedX`, `Breakdown.Freq.IsH1Field` and
`Breakdown.Freq.FieldOpRealized` of the folder `FreqTr`. Used by
`NavierStokes.Unforced.Uniqueness.RegGlue` and the modules `RegIdentify*`, and by
`NavierStokes.Unforced.Frac.RegPowerGlue`, `NavierStokes.Unforced.Frac.RegPowerIdentify` and
`NavierStokes.Unforced.FracCert.WeakSymbolL1`.

## What stays open

`FieldOpRealized` is a hypothesis of the last two theorems. The folder `FreqTr` proves it
(`Breakdown.Freq.fieldOpRealized`).
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq Breakdown.SmoothFlow.Internal.RegEmbed

private theorem memLp_partial {f : Space → Coef} (hm : AEStronglyMeasurable f volume)
    (hf : ∀ m, hsNormSq m f < ⊤) (k : Fin 3) : MemLp (partialField (physField f) k) 2 volume := by
  have h := hasMoments_of hm hf
  rw [partialField_physField h k]
  exact memLp_realVec_freqTrInv (hasMoments_dmul h k).integrable (memLp_dmul h hf k)

/-- The physical field of a solenoidal symbol `f` with every `Hᵐ` norm finite is smooth and
divergence-free. It and its first partial derivatives are square integrable. Here `f` is measurable
up to a null set, and the conclusion is `IsH1Field (physField f)`. -/
theorem isH1Field_physField {f : Space → Coef} (hm : AEStronglyMeasurable f volume)
    (hs : IsSolenoidalSymbol f) (hf : ∀ m, hsNormSq m f < ⊤) : IsH1Field (physField f) := by
  have h := hasMoments_of hm hf
  refine ⟨realVec.contDiff.comp (contDiff_freqTrInv h), fun x => ?_,
    memLp_realVec_freqTrInv h.integrable (memLp_self hm hf), memLp_partial hm hf⟩
  unfold divergenceAt
  have e : ∀ i : Fin 3, (fderiv ℝ (physField f) x (unitVector i)) i = (𝓕⁻ (dmul i f) x i).re := by
    intro i
    have := congrFun (partialField_physField h i) x
    simp only [partialField] at this
    rw [this]
    rfl
  simp_rw [e]
  rw [← Complex.re_sum, sum_freqTrInv_dmul h hs x, Complex.zero_re]

private theorem conjSym_of {f : Space → Coef} (hs : IsSolenoidalSymbol f) :
    ∀ ξ, f (-ξ) = conjVec (f ξ) := fun ξ => (hs ξ).2

private theorem complexify_partial {f : Space → Coef} (hm : AEStronglyMeasurable f volume)
    (hs : IsSolenoidalSymbol f) (hf : ∀ m, hsNormSq m f < ⊤) (k : Fin 3) :
    complexify (toLpOrZero 2 (partialField (physField f) k)) =
      freqTrL2.symm (toLpOrZero 2 (dmul k f)) := by
  have h := hasMoments_of hm hf
  have hg1 := (hasMoments_dmul h k).integrable
  have hg2 := memLp_dmul h hf k
  have hP := memLp_partial hm hf k
  apply Lp.ext
  have e1 : toLpOrZero 2 (partialField (physField f) k) = hP.toLp _ := by simp [toLpOrZero, hP]
  rw [e1]
  change (ContinuousLinearMap.compLpL 2 volume complexifyVec (hP.toLp _) : Space → Coef) =ᵐ[volume] _
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec (hP.toLp _),
    hP.coeFn_toLp, freqTrInv_ae hg1 hg2] with ξ a b c
  rw [a, b, ← c, partialField_physField h k]
  exact Freq.complexifyVec_realVec (conjVec_freqTrInv hg1 (conjSym_dmul (conjSym_of hs) k) ξ)

private theorem sum_gradSymbol_dmul (f : Space → Coef) (ξ : Space) :
    gradSymbol 0 ξ • dmul 0 f ξ + gradSymbol 1 ξ • dmul 1 f ξ + gradSymbol 2 ξ • dmul 2 f ξ =
      (((2 * π * ‖ξ‖ : ℝ)) : ℂ) • f ξ := by
  simp only [dmul, smul_smul, ← add_smul]
  congr 1
  exact sum_three_neg_I_div_mul_eq _ _ _ _ (norm_sq_three ξ)

private theorem ofGrad_physField_ae (hR : FieldOpRealized) {f : Space → Coef}
    (hm : AEStronglyMeasurable f volume) (hs : IsSolenoidalSymbol f) (hf : ∀ m, hsNormSq m f < ⊤) :
    (ofGrad (physField f) : Space → Coef) =ᵐ[volume] fun ξ => (((2 * π * ‖ξ‖ : ℝ)) : ℂ) • f ξ := by
  have h := hasMoments_of hm hf
  have hk : ∀ k : Fin 3, (fieldOp id (fun ξ => cmul (gradSymbol k ξ))
      (freqTrR (complexify (toLpOrZero 2 (partialField (physField f) k)))) : Space → Coef)
        =ᵐ[volume] fun ξ => gradSymbol k ξ • dmul k f ξ := by
    intro k
    rw [complexify_partial hm hs hf k]
    have e : freqTrR (freqTrL2.symm (toLpOrZero 2 (dmul k f))) = toLpOrZero 2 (dmul k f) :=
      freqTrL2.apply_symm_apply _
    rw [e]
    filter_upwards [Freq.gradOp_ae hR k (toLpOrZero 2 (dmul k f)), Freq.toLpOrZero_ae_eq (memLp_dmul h hf k)]
      with ξ a b
    rw [a, b]
  unfold ofGrad
  simp only [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (_ + _ : L2C) _, Lp.coeFn_add (_ : L2C) _, hk 0, hk 1, hk 2]
    with ξ a1 a2 b0 b1 b2
  rw [a1, Pi.add_apply, a2, Pi.add_apply, b0, b1, b2]
  exact sum_gradSymbol_dmul f ξ

private theorem ofGrad_physField_mem (hR : FieldOpRealized) {f : Space → Coef}
    (hm : AEStronglyMeasurable f volume) (hs : IsSolenoidalSymbol f) (hf : ∀ m, hsNormSq m f < ⊤) :
    ofGrad (physField f) ∈ Sig := by
  have hae := ofGrad_physField_ae hR hm hs hf
  simp only [Sig, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    _root_.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
  constructor
  · apply Lp.ext
    filter_upwards [hR (ContinuousLinearEquiv.neg ℝ) (fun _ => conjVec) ‖conjVec‖
      aestronglyMeasurable_const (fun _ => le_rfl) (ofGrad (physField f)), ae_comp_neg hae, hae]
      with ξ a b c
    change (reflConj (ofGrad (physField f)) : Space → Coef) ξ = _ at a
    rw [a]
    change conjVec ((ofGrad (physField f) : Space → Coef) (-ξ)) = _
    rw [b, c]
    simp only [norm_neg, conjVec_smul, (hs ξ).2, Freq.conjVec_conjVec,
      Complex.star_def, Complex.conj_ofReal]
  · apply Lp.ext
    have hL := hR (ContinuousLinearEquiv.refl ℝ Space) longitudinal 1 ?_ ?_ (ofGrad (physField f))
    · filter_upwards [hL, hae, Lp.coeFn_zero Coef 2 volume] with ξ a b c
      change (fieldOp id longitudinal (ofGrad (physField f)) : Space → Coef) ξ = _ at a
      rw [a, c]
      change longitudinal ξ ((ofGrad (physField f) : Space → Coef) ξ) = 0
      rw [b]
      simp only [longitudinal, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_smul_right, Freq.inner_freqVec, (hs ξ).1, mul_zero, zero_smul, smul_zero]
    · exact Freq.aesm_longitudinal
    · exact Freq.norm_longitudinal_le

/-- If `FieldOpRealized` holds, the embedded physical field `embedX (physField f)` equals
`2π |ξ| f(ξ)` for almost every `ξ`. Here `f` is a solenoidal symbol, measurable up to a null set,
with every `Hᵐ` norm finite. -/
theorem coe_embedX_physField (hR : FieldOpRealized) {f : Space → Coef}
    (hm : AEStronglyMeasurable f volume) (hs : IsSolenoidalSymbol f) (hf : ∀ m, hsNormSq m f < ⊤) :
    ((embedX (physField f) : X) : Space → Coef) =ᵐ[volume]
      fun ξ => (((2 * π * ‖ξ‖ : ℝ)) : ℂ) • f ξ := by
  have e : ((embedX (physField f) : X) : L2C) = ofGrad (physField f) := by
    simp [embedX, ofGrad_physField_mem hR hm hs hf]
  rw [e]
  exact ofGrad_physField_ae hR hm hs hf

/-- If `FieldOpRealized` holds, then `‖embedX (physField f)‖² = 4π² ‖f‖²_{Ḣ¹}`, with
`‖f‖²_{Ḣ¹} = homNormSq 1 f`. Here `f` is a solenoidal symbol, measurable up to a null set, with
every `Hᵐ` norm finite. -/
theorem norm_embedX_physField_sq (hR : FieldOpRealized) {f : Space → Coef}
    (hm : AEStronglyMeasurable f volume) (hs : IsSolenoidalSymbol f) (hf : ∀ m, hsNormSq m f < ⊤) :
    ‖embedX (physField f)‖ ^ 2 = 4 * π ^ 2 * (homNormSq 1 f).toReal := by
  have e : ((embedX (physField f) : X) : L2C) = ofGrad (physField f) := by
    simp [embedX, ofGrad_physField_mem hR hm hs hf]
  have hn : ‖embedX (physField f)‖ = ‖ofGrad (physField f)‖ := by rw [← e]; rfl
  rw [hn, Lp.norm_def, eLpNorm_congr_ae (ofGrad_physField_ae hR hm hs hf),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((Lp.aestronglyMeasurable (ofGrad (physField f))).congr (ofGrad_physField_ae hR hm hs hf))]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hpt : ∀ ξ : Space, ‖(((2 * π * ‖ξ‖ : ℝ)) : ℂ) • f ξ‖ₑ ^ 2 =
      ENNReal.ofReal (4 * π ^ 2) * (ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * ‖f ξ‖ₑ ^ 2) := by
    intro ξ
    rw [eNorm_smul, mul_pow, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

end Breakdown.SmoothFlow
