/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegPhysAuxProduct
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxPressure
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxSmooth
public import PDE.Analysis.Complex.Definitions

/-!
# The terms of the Navier–Stokes equations for the physical field of a solution

Let `F` be a curve of symbols that is continuous in every `Hᵐ` on `[0, T]`, satisfies the Duhamel
formula and is solenoidal at each time, and let `u(t)` be the physical field of `F(t)`. We compute
the terms of the Navier–Stokes equations for `u`, starting with
`Breakdown.SmoothFlow.smooth_physField_curve`: `u` is smooth on `[0, T] × ℝ³` when `T > 0`. The time
derivative, the advection term, the Laplacian and the pressure gradient are physical fields of
explicit symbols, and `u` is divergence-free. `Breakdown.SmoothFlow.isSolutionOn_physField` in
`NavierStokes.Unforced.Uniqueness.RegPhys` puts them together.

## Motivation

To check the Navier–Stokes equations for the physical field of a solution on the Fourier side,
each term must be computed: the smoothness, the time derivative, the advection term, the
Laplacian, the pressure gradient and the divergence. This module does so along the curve. It
serves the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

Along a curve `F` that is continuous in every `Hᵐ`, each `F(t)` is integrable against every
weight `(1 + |ξ|)ᵏ`, and the curve is smooth in time with values in these weighted `L¹` spaces.
The same holds for the pressure symbol, written as a vector symbol with one nonzero component.
The inverse Fourier transform of such a curve is smooth in `(t, x)`, its time derivative is the
inverse Fourier transform of the time derivative of the symbol, and derivatives in `x` multiply
the symbol by `2πi ξ`. The statements of this module are these facts for the curve `F`.

## Main results

All statements are for `T > 0` and a curve `F` that is continuous in every `Hᵐ` on `[0, T]`,
satisfies the Duhamel formula and is solenoidal at each time; `u(t)` is the physical field of
`F(t)` and `p(t)` the physical scalar of the pressure symbol of `F(t)`.

* **all** `Breakdown.SmoothFlow.smooth_physField_curve`,
  `Breakdown.SmoothFlow.smooth_pressure_curve`: `u` and `p` are smooth on `[0, T] × ℝ³`.
* **all** `Breakdown.SmoothFlow.hasDerivAt_physField_curve`: for `0 < t < T` and every `x`,
  `∂ₜu(t, x)` is the physical field of `-4π² |ξ|² F(t) + N(F(t))` at `x`.
* **all** `Breakdown.SmoothFlow.advectionAt_physField_curve`,
  `Breakdown.SmoothFlow.sumSecondPartialsAt_physField_curve`,
  `Breakdown.SmoothFlow.gradientAt_pressure_curve`: `(u · ∇)u`, `Δu` and `∇p` at time `t` are the
  physical fields of the advection symbol, of `-4π² |ξ|² F(t)` and of `2πi p̂(ξ) ξ`.
* **all** `Breakdown.SmoothFlow.divergenceAt_physField_curve`: `div u(t) = 0`.
* **all** `Breakdown.SmoothFlow.integrable_symbols_curve`: the four symbols above are integrable.

## Relations

Uses `Breakdown.SmoothFlow.contDiffOn_freqTrInv_curve`,
`Breakdown.SmoothFlow.hasDerivAt_freqTrInv_curve`, `Breakdown.SmoothFlow.contDiffOn_toWeightL1`,
`Breakdown.SmoothFlow.contDiffOn_toWeightL1_pressureSingle`,
`Breakdown.SmoothFlow.advectionAt_physField`, `Breakdown.SmoothFlow.sumSecondPartialsAt_physField`,
`Breakdown.SmoothFlow.gradientAt_physScalar` and `Breakdown.SmoothFlow.divergenceAt_physField`.
Used by `Breakdown.SmoothFlow.isSolutionOn_physField` in
`NavierStokes.Unforced.Uniqueness.RegPhys`; `NavierStokes.Unforced.CertTorus.WienerSolution`
imports the module.

## What stays open

Nothing beyond the hypotheses on the curve.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private def singleVec : Coef := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)

private theorem freqTrInv_smul_single (g : Space → ℂ) (x : Space) :
    𝓕⁻ (fun ξ => g ξ • singleVec) x = (𝓕⁻ g x) • singleVec := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_smul]
  rw [integral_smul_const]
  simp only [smul_eq_mul]

private theorem single_apply_zero (z : ℂ) : (z • singleVec) (0 : Fin 3) = z := by
  simp [singleVec]

private theorem aesm_of_single {g : Space → ℂ}
    (h : AEStronglyMeasurable (fun ξ => g ξ • singleVec) volume) : AEStronglyMeasurable g volume := by
  have h2 := (EuclideanSpace.proj (0 : Fin 3) : Coef →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable h
  refine h2.congr (Eventually.of_forall fun ξ => ?_)
  exact single_apply_zero (g ξ)

private def firstRe : Coef →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj (0 : Fin 3) : Coef →L[ℂ] ℂ).restrictScalars ℝ)

private theorem physScalar_eq (g : Space → ℂ) (x : Space) :
    physScalar g x = firstRe (𝓕⁻ (fun ξ => g ξ • singleVec) x) := by
  rw [freqTrInv_smul_single]
  simp [firstRe, physScalar, singleVec]

section Curve

variable {T : ℝ} {F : ℝ → Space → Coef}

theorem smooth_physField_curve (hT : 0 < T) (hF : ∀ m, IsHsCurve m F 0 T)
    (hd : IsVarConstSymbol F 0 T) (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => physField (F z.1) z.2) (Icc 0 T ×ˢ univ) := by
  have h := contDiffOn_freqTrInv_curve hT (fun t ht k => memLp_weight_of_curve hF ht k)
    (contDiffOn_toWeightL1 hT hF hd hs)
  exact realVec.contDiff.comp_contDiffOn h

theorem smooth_pressure_curve (hT : 0 < T) (hF : ∀ m, IsHsCurve m F 0 T)
    (hd : IsVarConstSymbol F 0 T) (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => physScalar (pressureSymbol (F z.1)) z.2)
      (Icc 0 T ×ˢ univ) := by
  have h := contDiffOn_freqTrInv_curve hT
    (c := fun τ ξ => pressureSymbol (F τ) ξ • singleVec)
    (fun t ht k => memLp_pressureSymbol_single (fun k => memLp_weight_of_curve hF ht k) (hs t ht) k)
    (contDiffOn_toWeightL1_pressureSingle hT hF hd hs)
  have h2 := firstRe.contDiff.comp_contDiffOn h
  refine h2.congr fun z _ => ?_
  exact physScalar_eq _ _

private theorem memLp_sspSymbol {f : Space → Coef} {k : ℕ} (hf : MemLp f 1 (weightL1Measure (k + 2))) :
    MemLp (sspSymbol f) 1 (weightL1Measure k) := by
  have hg := memLp_weight_shift hf
  have hm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable.mono_ac (volume_ac_weightL1 _)
  refine hg.of_le_mul (c := 4 * π ^ 2) ?_ (Eventually.of_forall fun ξ => ?_)
  · refine AEStronglyMeasurable.mono_ac (weight_ac_volume k) ?_
    exact (Continuous.aestronglyMeasurable (f := fun ξ : Space => (((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ))
      (by fun_prop)).neg.smul hm
  · have h0 : (0 : ℝ) ≤ 1 + ‖ξ‖ := by positivity
    simp only [sspSymbol, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg h0 2)]
    rw [abs_of_nonneg (by positivity)]
    have : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by gcongr; linarith
    have hf0 := norm_nonneg (f ξ)
    have hp : 0 ≤ 4 * π ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hp]

private theorem memLp_pressure_single_curve (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    MemLp (fun ξ => pressureSymbol (F t) ξ • singleVec) 1 (weightL1Measure k) :=
  memLp_pressureSymbol_single (fun k => memLp_weight_of_curve hF ht k) (hs t ht) k

private theorem norm_smul_singleVec (z : ℂ) : ‖z • singleVec‖ = ‖z‖ := by
  rw [norm_smul]
  simp [singleVec]

private theorem memLp_gradPressure_curve (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    MemLp (gradPressureSymbol (F t)) 1 (weightL1Measure k) ∧
      MemLp (fun ξ => pressureSymbol (F t) ξ • freqVec ξ) 1 (weightL1Measure k) := by
  have hp := memLp_pressure_single_curve hF hs ht (k + 1)
  have hg := memLp_weight_shift (j := 1) hp
  have hm : AEStronglyMeasurable (fun ξ => pressureSymbol (F t) ξ • singleVec) volume :=
    hp.aestronglyMeasurable.mono_ac (volume_ac_weightL1 _)
  have hmp : AEStronglyMeasurable (pressureSymbol (F t)) volume := aesm_of_single hm
  have hfv : Continuous freqVec := complexifyVec.continuous
  have hb : ∀ ξ, ‖pressureSymbol (F t) ξ • freqVec ξ‖ ≤
      1 * ‖((1 + ‖ξ‖) ^ 1 : ℝ) • (pressureSymbol (F t) ξ • singleVec)‖ := by
    intro ξ
    rw [norm_smul, Freq.norm_freqVec, one_mul, norm_smul, norm_smul_singleVec, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), pow_one, mul_comm]
    gcongr
    linarith
  have h1 : MemLp (fun ξ => pressureSymbol (F t) ξ • freqVec ξ) 1 (weightL1Measure k) :=
    hg.of_le_mul ((hmp.smul hfv.aestronglyMeasurable).mono_ac (weight_ac_volume k))
      (Eventually.of_forall hb)
  refine ⟨?_, h1⟩
  refine MemLp.ae_eq (Eventually.of_forall fun ξ => ?_) (h1.const_smul (2 * (π : ℂ) * Complex.I))
  simp only [Pi.smul_apply, gradPressureSymbol, smul_smul]

private theorem integrable_pressure_curve (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (pressureSymbol (F t)) := by
  have hp := integrable_of_memLp_weight (memLp_pressure_single_curve hF hs ht 0)
  have h2 := (EuclideanSpace.proj (0 : Fin 3) : Coef →L[ℂ] ℂ).integrable_comp hp
  refine h2.congr (Eventually.of_forall fun ξ => ?_)
  exact single_apply_zero _

private theorem memLp_timeDeriv_curve (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    MemLp (timeDerivSymbol (F t)) 1 (weightL1Measure k) := by
  have hl := memLp_sspSymbol (memLp_weight_of_curve hF ht (k + 2))
  have hg := (memLp_gradPressure_curve hF hs ht k).1
  have ha := memLp_advectionSymbol (fun k => memLp_weight_of_curve hF ht k) k
  have he : timeDerivSymbol (F t) = fun ξ => sspSymbol (F t) ξ - gradPressureSymbol (F t) ξ -
      advectionSymbol (F t) ξ := by
    funext ξ
    exact eq_sub_of_add_eq (timeDerivSymbol_add_advectionSymbol _ ξ)
  rw [he]
  exact (hl.sub hg).sub ha

/-- The time derivative of the physical field of a solution `F` on the Fourier side is the physical
field of `-4π² |ξ|² F(t) + N(F(t))`. Here `T > 0` and `F` is a curve of symbols that is continuous
in every `Hᵐ` on `[0, T]`, satisfies the Duhamel formula `IsVarConstSymbol F 0 T` and is solenoidal
at each time of `[0, T]`. For `0 < t < T` and every `x`, `τ ↦ physField (F τ) x` has the derivative
`physField (timeDerivSymbol (F t)) x` at `t`. -/
theorem hasDerivAt_physField_curve (hT : 0 < T) (hF : ∀ m, IsHsCurve m F 0 T)
    (hd : IsVarConstSymbol F 0 T) (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Space) :
    HasDerivAt (fun τ => physField (F τ) x) (physField (timeDerivSymbol (F t)) x) t := by
  have htc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have h := hasDerivAt_freqTrInv_curve (k := 0) ht (fun τ hτ => memLp_weight_of_curve hF hτ 0)
    (memLp_timeDeriv_curve hF hs htc 0) (hasDerivWithinAt_toWeightL1 hT hF hd hs 0 htc) x
  exact realVec.hasFDerivAt.comp_hasDerivAt t h

/-- The symbols of `∂ₜu`, `(u·∇)u`, `Δu` and `∇p` along a solution `F` on the Fourier side are
integrable at each time `t` in `[0, T]`. They are `timeDerivSymbol (F t)`, `advectionSymbol (F t)`,
`sspSymbol (F t)` and `gradPressureSymbol (F t)`, for the physical field `u(t) = physField (F t)`
and its pressure `p`. Here `T > 0` and `F` is a curve of symbols that is continuous in every `Hᵐ` on
`[0, T]`, satisfies the Duhamel formula `IsVarConstSymbol F 0 T` and is solenoidal at each time of
`[0, T]`. -/
theorem integrable_symbols_curve (_hT : 0 < T) (hF : ∀ m, IsHsCurve m F 0 T)
    (_hd : IsVarConstSymbol F 0 T) (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (timeDerivSymbol (F t)) ∧ Integrable (advectionSymbol (F t)) ∧
      Integrable (sspSymbol (F t)) ∧ Integrable (gradPressureSymbol (F t)) :=
  ⟨integrable_of_memLp_weight (memLp_timeDeriv_curve hF hs ht 0),
    integrable_of_memLp_weight (memLp_advectionSymbol (fun k => memLp_weight_of_curve hF ht k) 0),
    integrable_of_memLp_weight (memLp_sspSymbol (memLp_weight_of_curve hF ht (0 + 2))),
    integrable_of_memLp_weight (memLp_gradPressure_curve hF hs ht 0).1⟩

theorem advectionAt_physField_curve (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space) :
    advectionAt (physField (F t)) x = physField (advectionSymbol (F t)) x :=
  advectionAt_physField (fun k => memLp_weight_of_curve hF ht k) (hs t ht) x

theorem sumSecondPartialsAt_physField_curve (hF : ∀ m, IsHsCurve m F 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space) :
    sumSecondPartialsAt (physField (F t)) x = physField (sspSymbol (F t)) x :=
  sumSecondPartialsAt_physField (memLp_weight_of_curve hF ht 2) x

theorem gradientAt_pressure_curve (_hT : 0 < T) (hF : ∀ m, IsHsCurve m F 0 T)
    (_hd : IsVarConstSymbol F 0 T) (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space) :
    gradientAt (physScalar (pressureSymbol (F t))) x = physField (gradPressureSymbol (F t)) x :=
  gradientAt_physScalar (integrable_pressure_curve hF hs ht)
    (integrable_of_memLp_weight (memLp_gradPressure_curve hF hs ht 0).2) x

/-- The physical field of `F(t)` is divergence free: `divergenceAt (physField (F t)) x = 0` for `t`
in `[0, T]` and every `x`. Here `F` is a curve of symbols that is continuous in every `Hᵐ` on
`[0, T]` (`IsHsCurve m F 0 T` for all `m`) and solenoidal at each time of `[0, T]`. -/
theorem divergenceAt_physField_curve (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space) :
    divergenceAt (physField (F t)) x = 0 :=
  divergenceAt_physField (memLp_weight_of_curve hF ht 1) (fun ξ => ((hs t ht) ξ).1) x

end Curve

end Breakdown.SmoothFlow
