/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import NavierStokes.Unforced.FreqTr.FreqTrL1
public import PDE.Analysis.Complex.Definitions

/-!
# Bounds of the physical field by norms of its symbol

For a symbol `f`, the physical field is the real part of the inverse Fourier transform, and here its
energy and its gradient are bounded by Sobolev norms of `f`.
`Breakdown.SmoothFlow.energyBoundedOn_physField` says: for a curve of solenoidal symbols that is
continuous in `H³` on `[0, T]`, the physical fields have `∫ |u(t, x)|² dx` bounded on `[0, T]`.
`Breakdown.SmoothFlow.gradientBoundedOn_physField` bounds the fields and their first derivatives on
`[0, T] × ℝ³` for a curve continuous in `H⁴`, and `NavierStokes.Unforced.Uniqueness.RegGlue` uses
both.

## Motivation

The regularity statement asks that the classical solution built from a mild solution has bounded
energy and a bounded gradient. This module reads these bounds off the Sobolev norms of the Fourier
transform. It serves the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

The physical field of a symbol `f` is the real part of its inverse Fourier transform. By the
Plancherel identity its `L²` norm is at most `‖f‖_{L²}`. The inverse Fourier integral is bounded
by `∫ |f(ξ)| dξ` at every point, and its derivative by `2π ∫ |ξ| |f(ξ)| dξ`. Both integrals are
bounded by `C ‖f‖_{H³}`. Along a curve that is continuous in `Hᵐ` on a compact interval the
`Hᵐ` norm is bounded, which gives bounds that are uniform in time.

## Main results

* **all** `Breakdown.SmoothFlow.integral_sq_physField_le`: for a measurable solenoidal symbol `f`
  with `‖f‖_{H²}` finite, `∫ |u(x)|² dx ≤ ∫ |f(ξ)|² dξ`, where `u` is the physical field of `f`.
* **all** `Breakdown.SmoothFlow.norm_physField_le`,
  `Breakdown.SmoothFlow.norm_fderiv_physField_le`: for a measurable symbol with `‖f‖_{H³}` finite
  and every `x`, `|u(x)| ≤ ∫ |f(ξ)| dξ` and `‖Du(x)‖ ≤ 2π ∫ |ξ| |f(ξ)| dξ`.
* **all** `Breakdown.SmoothFlow.energyBoundedOn_physField`: for a curve of solenoidal symbols that
  is continuous in `H³` on `[0, T]`, the physical fields have `∫ |u(t, x)|² dx` bounded on
  `[0, T]`.
* **all** `Breakdown.SmoothFlow.gradientBoundedOn_physField`: for a curve that is continuous in
  `H⁴` on `[0, T]`, the physical fields and their first derivatives are bounded on
  `[0, T] × ℝ³`.

## Relations

Uses `Breakdown.SmoothFlow.freqL1Norm_le_hsNormSq` and `Breakdown.SmoothFlow.weightedFreqL1_le`
of `NavierStokes.Unforced.Uniqueness.RegToolkit`, and the agreement of the two Fourier transforms
on `L¹ ∩ L²` of `NavierStokes.Unforced.FreqTr.FreqTrL1`. The two uniform bounds are used by
`Breakdown.SmoothFlow.mildRegular_of_freq` in `NavierStokes.Unforced.Uniqueness.RegGlue` and by
`NavierStokes.Unforced.Frac.RegPowerGlue`; the pointwise bounds by
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxBilin` and
`NavierStokes.Unforced.Frac.RegPowerBilinPhys`.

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

private theorem opNorm_realVec_le : ‖realVec‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using Freq.norm_realVec_le z)

private theorem hsNormSq_zero_eq (f : Space → Coef) :
    hsNormSq 0 f = ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  simp [hsNormSq, hsWeight]

private theorem freqL1Norm_lt_top {f : Space → Coef} (hf : hsNormSq 2 f < ⊤) :
    freqL1Norm f < ⊤ := by
  obtain ⟨C, hC⟩ := freqL1Norm_le_hsNormSq
  exact (hC f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.ne))

private theorem gradFreqL1Norm_lt_top {f : Space → Coef} (hf : hsNormSq 3 f < ⊤) :
    gradFreqL1Norm f < ⊤ := by
  obtain ⟨C, hC⟩ := weightedFreqL1_le 1
  exact ((gradFreqL1Norm_le_weighted f).trans (hC f)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (show hsNormSq (1 + 2) f < ⊤ from hf).ne))

private theorem integrable_of_freqL1Norm {f : Space → Coef} (hm : AEStronglyMeasurable f volume)
    (h : freqL1Norm f < ⊤) : Integrable f volume :=
  ⟨hm, hasFiniteIntegral_iff_eNorm.2 h⟩

private theorem lintegral_sq_eq (g : Space → Coef) (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 = eLpNorm g 2 volume ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := g) (p := 2) two_ne_zero hg
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
  exact h.symm

private theorem memLp_two_of_hsNormSq {f : Space → Coef} (hm : AEStronglyMeasurable f volume)
    (h : hsNormSq 0 f < ⊤) : MemLp f 2 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [hsNormSq_zero_eq, lintegral_sq_eq _ hm] at h
  exact (ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero

/-- For a measurable solenoidal symbol `f` with `‖f‖_{H²}` finite, `∫ |u(x)|² dx ≤ ∫ |f(ξ)|² dξ`,
where `u` is the physical field of `f`. -/
theorem integral_sq_physField_le {f : Space → Coef} (hm : AEStronglyMeasurable f volume)
    (_hs : IsSolenoidalSymbol f) (hf : hsNormSq 2 f < ⊤) :
    ∫⁻ x, ENNReal.ofReal (‖physField f x‖ ^ 2) ≤ hsNormSq 0 f := by
  have h1 : MemLp f 1 volume :=
    memLp_one_iff_integrable.2 (integrable_of_freqL1Norm hm (freqL1Norm_lt_top hf))
  have h2 : MemLp f 2 volume := memLp_two_of_hsNormSq hm ((hsNormSq_le_of_le (by norm_num) f).trans_lt hf)
  have hae := Breakdown.Freq.freqTrL1L2.2 f h1 h2
  have hto : toLpOrZero 2 f = h2.toLp f := by simp [toLpOrZero, h2]
  have hnorm : eLpNorm (freqTrL2.symm (toLpOrZero 2 f) : Space → Coef) 2 volume =
      eLpNorm f 2 volume := by
    have e1 : (eLpNorm (freqTrL2.symm (toLpOrZero 2 f) : Space → Coef) 2 volume).toReal =
        (eLpNorm (toLpOrZero 2 f : Space → Coef) 2 volume).toReal := by
      rw [← Lp.norm_def, ← Lp.norm_def]
      exact LinearIsometryEquiv.norm_map _ _
    rw [ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)] at e1
    rw [e1, hto]
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp h2)
  calc ∫⁻ x, ENNReal.ofReal (‖physField f x‖ ^ 2) ≤ ∫⁻ x, ‖𝓕⁻ f x‖ₑ ^ 2 :=
        lintegral_mono fun x => by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (norm_nonneg _) (Freq.norm_realVec_le _) 2)
    _ = ∫⁻ x, ‖(freqTrL2.symm (toLpOrZero 2 f) : Space → Coef) x‖ₑ ^ 2 :=
        lintegral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
    _ = eLpNorm f 2 volume ^ 2 := by rw [lintegral_sq_eq _ (Lp.aestronglyMeasurable _), hnorm]
    _ = hsNormSq 0 f := by rw [hsNormSq_zero_eq, lintegral_sq_eq _ hm]

theorem norm_physField_le {f : Space → Coef} (hm : AEStronglyMeasurable f volume)
    (_hf : hsNormSq 3 f < ⊤) (x : Space) : ‖physField f x‖ ≤ (freqL1Norm f).toReal := by
  calc ‖physField f x‖ ≤ ‖𝓕⁻ f x‖ := Freq.norm_realVec_le _
    _ = ‖𝓕 f (-x)‖ := by rw [fourierInv_eq_fourier_neg]
    _ ≤ ∫ ξ, ‖f ξ‖ := Real.norm_fourier_le_integral_norm f (-x)
    _ = (freqL1Norm f).toReal := by rw [freqL1Norm, integral_norm_eq_lintegral_eNorm hm]

theorem norm_fderiv_physField_le {f : Space → Coef} (hm : AEStronglyMeasurable f volume)
    (hf : hsNormSq 3 f < ⊤) (x : Space) :
    ‖fderiv ℝ (physField f) x‖ ≤ 2 * π * (gradFreqL1Norm f).toReal := by
  have hw := freqL1Norm_lt_top ((hsNormSq_le_of_le (by norm_num) f).trans_lt hf)
  have hg := gradFreqL1Norm_lt_top hf
  have hi : Integrable f volume := integrable_of_freqL1Norm hm hw
  have hmeas : AEStronglyMeasurable (fun v : Space => ‖v‖ * ‖f v‖) volume :=
    continuous_norm.aestronglyMeasurable.mul hm.norm
  have hlin : ∫⁻ v, ENNReal.ofReal (‖v‖ * ‖f v‖) = gradFreqL1Norm f := by
    unfold gradFreqL1Norm
    refine lintegral_congr fun v => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
    simp only [ofReal_norm]
  have hi' : Integrable (fun v : Space => ‖v‖ * ‖f v‖) volume := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun v => by positivity), hlin]
    exact hg
  have hD := Real.hasFDerivAt_fourier hi hi' (-x)
  have hphys : physField f = fun y => realVec (𝓕 f (-y)) := by
    ext1 y
    simp only [physField, fourierInv_eq_fourier_neg]
  have hE : HasFDerivAt (physField f) (realVec.comp ((𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) f) (-x)).comp
      (-ContinuousLinearMap.id ℝ Space))) x := by
    rw [hphys]
    exact realVec.hasFDerivAt.comp x (hD.comp x (hasFDerivAt_id x).neg)
  rw [hE.fderiv]
  have hint : ∫ v, ‖VectorFourier.fourierSMulRight (innerSL ℝ) f v‖ ≤ ∫ v, 2 * π * (‖v‖ * ‖f v‖) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun v => norm_nonneg _)
      (hi'.const_mul (2 * π)) (Eventually.of_forall fun v => ?_)
    calc ‖VectorFourier.fourierSMulRight (innerSL ℝ) f v‖ ≤ 2 * π * ‖innerSL ℝ (E := Space)‖ * ‖v‖ * ‖f v‖ :=
          VectorFourier.norm_fourierSMulRight_le _ _ _
      _ ≤ 2 * π * 1 * ‖v‖ * ‖f v‖ := by gcongr; exact norm_innerSL_le ℝ
      _ = 2 * π * (‖v‖ * ‖f v‖) := by ring
  have hval : ∫ v, ‖v‖ * ‖f v‖ = (gradFreqL1Norm f).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun v => by positivity) hmeas, hlin]
  calc ‖realVec.comp ((𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) f) (-x)).comp
        (-ContinuousLinearMap.id ℝ Space))‖
      ≤ ‖realVec‖ * (‖𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) f) (-x)‖ *
          ‖-ContinuousLinearMap.id ℝ Space‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) f) (-x)‖ * 1) := by
        gcongr
        · exact opNorm_realVec_le
        · rw [norm_neg]
          exact ContinuousLinearMap.norm_id_le
    _ ≤ ∫ v, ‖VectorFourier.fourierSMulRight (innerSL ℝ) f v‖ := by
        rw [one_mul, mul_one]
        exact Real.norm_fourier_le_integral_norm _ _
    _ ≤ ∫ v, 2 * π * (‖v‖ * ‖f v‖) := hint
    _ = 2 * π * (gradFreqL1Norm f).toReal := by rw [integral_const_mul, hval]

private theorem hsNormSq_le_two_mul (m : ℕ) (f : Space → Coef) {g : Space → Coef}
    (hg : AEStronglyMeasurable g volume) :
    hsNormSq m f ≤ 2 * hsNormSq m (f - g) + 2 * hsNormSq m g := by
  unfold hsNormSq
  have hmeas : AEMeasurable (fun ξ => 2 * (ENNReal.ofReal (hsWeight m ξ) * ‖g ξ‖ₑ ^ 2)) volume := by
    have hw : Measurable fun ξ : Space => hsWeight m ξ := by
      unfold hsWeight
      fun_prop
    exact aemeasurable_const.mul
      ((ENNReal.measurable_ofReal.comp hw).aemeasurable.mul (hg.eNorm.pow_const 2))
  rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
    ← lintegral_add_right' _ hmeas]
  refine lintegral_mono fun ξ => ?_
  have hw0 : 0 ≤ hsWeight m ξ := pow_nonneg (by positivity) _
  have key : ‖f ξ‖ ^ 2 ≤ 2 * ‖(f - g) ξ‖ ^ 2 + 2 * ‖g ξ‖ ^ 2 := by
    have t : ‖f ξ‖ ≤ ‖(f - g) ξ‖ + ‖g ξ‖ := by
      rw [Pi.sub_apply]
      exact norm_le_norm_sub_add _ _
    nlinarith [norm_nonneg (f ξ), norm_nonneg ((f - g) ξ), norm_nonneg (g ξ),
      sq_nonneg (‖(f - g) ξ‖ - ‖g ξ‖)]
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
  simp only [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hw0]
  have e : ENNReal.ofReal (2 * (hsWeight m ξ * ‖(f - g) ξ‖ ^ 2) + 2 * (hsWeight m ξ * ‖g ξ‖ ^ 2)) =
      2 * ENNReal.ofReal (hsWeight m ξ * ‖(f - g) ξ‖ ^ 2) +
        2 * ENNReal.ofReal (hsWeight m ξ * ‖g ξ‖ ^ 2) := by
    have a1 : 0 ≤ hsWeight m ξ * ‖(f - g) ξ‖ ^ 2 := mul_nonneg hw0 (sq_nonneg _)
    have a2 : 0 ≤ hsWeight m ξ * ‖g ξ‖ ^ 2 := mul_nonneg hw0 (sq_nonneg _)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
  rw [← e]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_le_mul_of_nonneg_left key hw0]

private theorem hsNormSq_boundedOn {m : ℕ} {T : ℝ} {F : ℝ → Space → Coef}
    (hF : IsHsCurve m F 0 T) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ t ∈ Icc 0 T, hsNormSq m (F t) ≤ A := by
  have key := (isCompact_Icc (a := (0 : ℝ)) (b := T)).induction_on
    (p := fun s => ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ t ∈ s, t ∈ Icc 0 T → hsNormSq m (F t) ≤ A)
    ⟨0, ENNReal.zero_lt_top, fun t ht => ht.elim⟩
    (fun s u hsu ⟨A, hA, h⟩ => ⟨A, hA, fun t ht => h t (hsu ht)⟩)
    (fun s u ⟨A, hA, h⟩ ⟨B, hB, h'⟩ => ⟨max A B, max_lt hA hB, fun t ht htI =>
      ht.elim (fun h1 => (h t h1 htI).trans (le_max_left _ _))
        (fun h2 => (h' t h2 htI).trans (le_max_right _ _))⟩)
    (fun t₀ ht₀ => ⟨{t | hsNormSq m (F t - F t₀) ∈ Iio 1}, (hF.2 t₀ ht₀) (Iio_mem_nhds zero_lt_one),
      2 * 1 + 2 * hsNormSq m (F t₀),
      ENNReal.add_lt_top.2 ⟨by norm_num, ENNReal.mul_lt_top (by norm_num) (hF.1 t₀ ht₀).2⟩,
      fun t ht _ => (hsNormSq_le_two_mul m (F t) (hF.1 t₀ ht₀).1).trans (by
        gcongr
        exact le_of_lt ht)⟩)
  obtain ⟨A, hA, h⟩ := key
  exact ⟨A, hA, fun t ht => h t ht ht⟩

/-- For a curve of solenoidal symbols that is continuous in `H³` on `[0, T]`, the physical fields
have `∫ |u(t, x)|² dx` bounded on `[0, T]`. -/
theorem energyBoundedOn_physField {T : ℝ} {F : ℝ → Space → Coef} (hF : IsHsCurve 3 F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) :
    EnergyBoundedOn T (fun t => physField (F t)) := by
  obtain ⟨A, hA, hb⟩ := hsNormSq_boundedOn hF
  refine ⟨A.toReal, fun t ht => ?_⟩
  rw [ENNReal.ofReal_toReal hA.ne]
  exact (integral_sq_physField_le (hF.1 t ht).1 (hs t ht)
    ((hsNormSq_le_of_le (by norm_num) _).trans_lt (hF.1 t ht).2)).trans
    ((hsNormSq_le_of_le (by norm_num) _).trans (hb t ht))

/-- For a curve of symbols that is continuous in `H⁴` on `[0, T]`, the physical fields and their
first derivatives are bounded on `[0, T] × ℝ³`. -/
theorem gradientBoundedOn_physField {T : ℝ} {F : ℝ → Space → Coef} (hF : IsHsCurve 4 F 0 T) :
    GradientBoundedOn T (fun t => physField (F t)) := by
  obtain ⟨A, hA, hb⟩ := hsNormSq_boundedOn hF
  obtain ⟨C₁, h₁⟩ := freqL1Norm_le_hsNormSq
  obtain ⟨C₂, h₂⟩ := weightedFreqL1_le 1
  have hA' : A ^ (1 / 2 : ℝ) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA.ne).ne
  have hK₁ : ENNReal.ofReal C₁ * A ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA'
  have hK₂ : ENNReal.ofReal C₂ * A ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA'
  refine ⟨max (ENNReal.ofReal C₁ * A ^ (1 / 2 : ℝ)).toReal
    (2 * π * (ENNReal.ofReal C₂ * A ^ (1 / 2 : ℝ)).toReal), fun t ht x => ⟨?_, ?_⟩⟩
  · refine (norm_physField_le (hF.1 t ht).1
      ((hsNormSq_le_of_le (by norm_num) _).trans_lt (hF.1 t ht).2) x).trans
      (le_trans ?_ (le_max_left _ _))
    refine ENNReal.toReal_mono hK₁ ((h₁ (F t)).trans ?_)
    gcongr
    exact (hsNormSq_le_of_le (by norm_num) _).trans (hb t ht)
  · refine (norm_fderiv_physField_le (hF.1 t ht).1
      ((hsNormSq_le_of_le (by norm_num) _).trans_lt (hF.1 t ht).2) x).trans
      (le_trans ?_ (le_max_right _ _))
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hK₂
      (((gradFreqL1Norm_le_weighted (F t)).trans (h₂ (F t))).trans ?_)) (by positivity)
    gcongr
    exact (hsNormSq_le_of_le (by norm_num) _).trans (hb t ht)

end Breakdown.SmoothFlow
