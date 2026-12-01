/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxProduct
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxPressure
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxSmooth
public import PDE.Analysis.Complex.Definitions

/-!
# The field and the pressure of a smooth solution on the Fourier side, in physical space

## Motivation

A solution `F` on the Fourier side in all Sobolev classes should give a classical solution
in physical space. This module collects what is needed for that: smoothness of the field and
of the pressure in `(t, x)`, the time derivative, and the reading of `(-Δ)^α u` and of `∇p` as
fields of explicit symbols. It serves the regularity of mild solutions on `ℝ³`, in the
analogue with fractional dissipation (question `unforced`).

## The idea

The symbols of the solution lie in every space `L¹((1 + |ξ|)^k dξ)`. A weight shift shows
that `(2π|ξ|)^{2α} f` lies in the space with weight `k` when `f` lies in the space with weight
`k + 3`, since `(2π|ξ|)^{2α} ≤ (2π)³ (1 + |ξ|)³` for `0 ≤ α < 3/2`. The same holds for the
nonlinear term, the pressure symbol and the symbol `-(2π|ξ|)^{2α} f + N(f)` of the time
derivative. By the weighted curve statement the curve is smooth in time in every weighted
space, so its inverse Fourier transform is smooth in `(t, x)` and its time derivative is the
field of the derivative symbol. The pressure is treated in the same way. The identity for
`(-Δ)^α` of the field is the physical power statement.

## Main results

* **all** `Breakdown.SmoothFlow.powerPhysCurve_of`: for `1 < α < 3/2`,
  `PowerWeightCurveStatement α`, `PowerPressureCurveStatement α` and
  `PowerPhysPowerStatement α` imply `PowerPhysCurveStatement α`: for a solenoidal curve `F` in
  all Sobolev classes on `[0, T]` with the Duhamel formula, `physField (F t)` and
  `physScalar (pressureSymbol (F t))` are smooth on `[0, T] × ℝ³`; the time derivative of the
  field at `x` is `physField (powerTimeDerivSymbol α (F t)) x` for `0 < t < T`; the four
  symbols involved are integrable; `fractionalPowerAt α (physField (F t))` is the field of
  `powerSymbol α (F t)`; and the gradient of the pressure is the field of
  `gradPressureSymbol (F t)`.
* **general lemma** `Breakdown.SmoothFlow.PowerInternal.memLp_powerSymbol'`: for `0 ≤ α < 3/2`, if
  `f` is in `L¹` with weight `k + 3` then `powerSymbol α f` is in `L¹` with weight `k`.
* **general lemma** `Breakdown.SmoothFlow.PowerInternal.power_weight_le`: for `0 ≤ α < 3/2`,
  `(2π‖ξ‖)^{2α} ≤ (2π)³ (1 + ‖ξ‖)³`.
* **all** `Breakdown.SmoothFlow.PowerInternal.memLp_powerTimeDeriv'`,
  `Breakdown.SmoothFlow.PowerInternal.memLp_nonlin'`,
  `Breakdown.SmoothFlow.PowerInternal.memLp_gradPressure'`: along a solenoidal curve in all
  Sobolev classes, the symbols of the time derivative, of the nonlinear term and of the
  pressure gradient are in every weighted `L¹` space.

The other 11 public declarations treat a scalar symbol as a vector symbol along a fixed unit
vector (`unitVec`, `firstReal`), prove integrability of the pressure symbol, and split the
nonlinear symbol into the pressure gradient and the advection symbol.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpaceReg`. The module uses the
physical-space lemmas of the folder `Uniqueness`
(`NavierStokes.Unforced.Uniqueness.RegPhysAuxProduct`,
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressure`,
`NavierStokes.Unforced.Uniqueness.RegPhysAuxSmooth`). The end theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`; two lemmas are used by
`NavierStokes.Unforced.FracCert.DecayPressureDiv` and
`NavierStokes.Unforced.FracCert.DecayPressureTrace`.

The module uses the shared lemma `Breakdown.SmoothFlow.memLp_weight_shift` of
`NavierStokes.Unforced.Uniqueness.RegPhysAuxBasic`.

## What stays open

The three propositions are hypotheses here; `Breakdown.SmoothFlow.powerWeightCurve_of`,
`Breakdown.SmoothFlow.powerPressureCurve_of` and `Breakdown.SmoothFlow.powerPhysPower_of`
prove them.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

namespace PowerInternal

def unitVec : Coef := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)

theorem inverseTransform_smul_unitVec (g : Space → ℂ) (x : Space) :
    𝓕⁻ (fun ξ => g ξ • unitVec) x = (𝓕⁻ g x) • unitVec := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_smul]
  rw [integral_smul_const]
  simp only [smul_eq_mul]

theorem unitVec_apply_zero (z : ℂ) : (z • unitVec) (0 : Fin 3) = z := by
  simp [unitVec]

theorem aesm_of_unitVec {g : Space → ℂ}
    (h : AEStronglyMeasurable (fun ξ => g ξ • unitVec) volume) : AEStronglyMeasurable g volume := by
  have h2 := (EuclideanSpace.proj (0 : Fin 3) : Coef →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable h
  refine h2.congr (Eventually.of_forall fun ξ => ?_)
  exact unitVec_apply_zero (g ξ)

def firstReal : Coef →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj (0 : Fin 3) : Coef →L[ℂ] ℂ).restrictScalars ℝ)

theorem physScalar_eq_firstReal (g : Space → ℂ) (x : Space) :
    physScalar g x = firstReal (𝓕⁻ (fun ξ => g ξ • unitVec) x) := by
  rw [inverseTransform_smul_unitVec]
  simp [firstReal, physScalar, unitVec]

theorem norm_smul_unitVec (z : ℂ) : ‖z • unitVec‖ = ‖z‖ := by
  rw [norm_smul]
  simp [unitVec]

theorem power_weight_le (α : ℝ) (hα : 0 ≤ α) (hα2 : α < 3 / 2) (ξ : Space) :
    (2 * π * ‖ξ‖) ^ (2 * α) ≤ (2 * π) ^ 3 * (1 + ‖ξ‖) ^ 3 := by
  have hx : (1 : ℝ) ≤ 2 * π * (1 + ‖ξ‖) := by
    have h1 : (1 : ℝ) ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
    have h2 : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
    nlinarith
  calc (2 * π * ‖ξ‖) ^ (2 * α) ≤ (2 * π * (1 + ‖ξ‖)) ^ (2 * α) := by
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        have : (0 : ℝ) ≤ 2 * π := by positivity
        nlinarith
    _ ≤ (2 * π * (1 + ‖ξ‖)) ^ ((3 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
    _ = (2 * π) ^ 3 * (1 + ‖ξ‖) ^ 3 := by rw [Real.rpow_natCast, mul_pow]

theorem memLp_powerSymbol' {α : ℝ} (hα : 0 ≤ α) (hα2 : α < 3 / 2) {f : Space → Coef} {k : ℕ}
    (hf : MemLp f 1 (weightL1Measure (k + 3))) :
    MemLp (powerSymbol α f) 1 (weightL1Measure k) := by
  have hg := memLp_weight_shift hf
  have hm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable.mono_ac (volume_ac_weightL1 _)
  have hc : Measurable (fun ξ : Space => (((2 * π * ‖ξ‖) ^ (2 * α) : ℝ) : ℂ)) := by
    fun_prop
  refine hg.of_le_mul (c := (2 * π) ^ 3) ?_ (Eventually.of_forall fun ξ => ?_)
  · exact AEStronglyMeasurable.mono_ac (weight_ac_volume k) (hc.aestronglyMeasurable.smul hm)
  · have h0 : (0 : ℝ) ≤ 1 + ‖ξ‖ := by positivity
    simp only [powerSymbol, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg h0 3)]
    rw [abs_of_nonneg (by positivity)]
    have hb := power_weight_le α hα hα2 ξ
    have hf0 := norm_nonneg (f ξ)
    calc (2 * π * ‖ξ‖) ^ (2 * α) * ‖f ξ‖ ≤ (2 * π) ^ 3 * (1 + ‖ξ‖) ^ 3 * ‖f ξ‖ :=
          mul_le_mul_of_nonneg_right hb hf0
      _ = (2 * π) ^ 3 * ((1 + ‖ξ‖) ^ 3 * ‖f ξ‖) := by ring

section Curve

variable {T : ℝ} {F : ℝ → Space → Coef}

theorem memLp_pressure_unitVec (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    MemLp (fun ξ => pressureSymbol (F t) ξ • unitVec) 1 (weightL1Measure k) :=
  memLp_pressureSymbol_single (fun k => memLp_weight_of_curve hF ht k) (hs t ht) k

theorem memLp_gradPressure' (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    MemLp (gradPressureSymbol (F t)) 1 (weightL1Measure k) ∧
      MemLp (fun ξ => pressureSymbol (F t) ξ • freqVec ξ) 1 (weightL1Measure k) := by
  have hp := memLp_pressure_unitVec hF hs ht (k + 1)
  have hg := memLp_weight_shift (j := 1) hp
  have hm : AEStronglyMeasurable (fun ξ => pressureSymbol (F t) ξ • unitVec) volume :=
    hp.aestronglyMeasurable.mono_ac (volume_ac_weightL1 _)
  have hmp : AEStronglyMeasurable (pressureSymbol (F t)) volume := aesm_of_unitVec hm
  have hfv : Continuous freqVec := complexifyVec.continuous
  have hb : ∀ ξ, ‖pressureSymbol (F t) ξ • freqVec ξ‖ ≤
      1 * ‖((1 + ‖ξ‖) ^ 1 : ℝ) • (pressureSymbol (F t) ξ • unitVec)‖ := by
    intro ξ
    rw [norm_smul, Freq.norm_freqVec, one_mul, norm_smul, norm_smul_unitVec, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), pow_one, mul_comm]
    gcongr
    linarith
  have h1 : MemLp (fun ξ => pressureSymbol (F t) ξ • freqVec ξ) 1 (weightL1Measure k) :=
    hg.of_le_mul ((hmp.smul hfv.aestronglyMeasurable).mono_ac (weight_ac_volume k))
      (Eventually.of_forall hb)
  refine ⟨?_, h1⟩
  refine MemLp.ae_eq (Eventually.of_forall fun ξ => ?_) (h1.const_smul (2 * (π : ℂ) * Complex.I))
  simp only [Pi.smul_apply, gradPressureSymbol, smul_smul]

theorem integrable_pressure' (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (pressureSymbol (F t)) := by
  have hp := integrable_of_memLp_weight (memLp_pressure_unitVec hF hs ht 0)
  have h2 := (EuclideanSpace.proj (0 : Fin 3) : Coef →L[ℂ] ℂ).integrable_comp hp
  refine h2.congr (Eventually.of_forall fun ξ => ?_)
  exact unitVec_apply_zero _

theorem nonlinSymbol_eq' (f : Space → Coef) (ξ : Space) :
    nonlinSymbol f ξ = -gradPressureSymbol f ξ - advectionSymbol f ξ := by
  have h := timeDerivSymbol_add_advectionSymbol f ξ
  simp only [timeDerivSymbol, sspSymbol] at h
  have h2 : nonlinSymbol f ξ = -gradPressureSymbol f ξ - advectionSymbol f ξ := by
    rw [neg_sub_left]
    rw [eq_neg_iff_add_eq_zero]
    rw [← sub_eq_zero] at h
    rw [← h]
    abel
  exact h2

theorem memLp_nonlin' (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    MemLp (nonlinSymbol (F t)) 1 (weightL1Measure k) := by
  have hg := (memLp_gradPressure' hF hs ht k).1
  have ha := memLp_advectionSymbol (fun k => memLp_weight_of_curve hF ht k) k
  have he : nonlinSymbol (F t) = fun ξ => -gradPressureSymbol (F t) ξ - advectionSymbol (F t) ξ := by
    funext ξ
    exact nonlinSymbol_eq' _ ξ
  rw [he]
  exact hg.neg.sub ha

theorem memLp_powerTimeDeriv' {α : ℝ} (hα : 0 ≤ α) (hα2 : α < 3 / 2)
    (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    MemLp (powerTimeDerivSymbol α (F t)) 1 (weightL1Measure k) := by
  have hp := memLp_powerSymbol' hα hα2 (memLp_weight_of_curve hF ht (k + 3))
  have hn := memLp_nonlin' hF hs ht k
  exact hp.neg.add hn

end Curve

end PowerInternal

open PowerInternal in
theorem powerPhysCurve_of (α : ℝ) (hα : 1 < α) (hα2 : α < 3 / 2) (h1 : PowerWeightCurveStatement α)
    (h2 : PowerPressureCurveStatement α) (h3 : PowerPhysPowerStatement α) :
    PowerPhysCurveStatement α := by
  intro T hT F hF hd hs
  have hα0 : 0 ≤ α := by linarith
  obtain ⟨hder, hsm⟩ := h1 T hT F hF hd hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := contDiffOn_freqTrInv_curve hT (fun t ht k => memLp_weight_of_curve hF ht k) hsm
    exact realVec.contDiff.comp_contDiffOn h
  · have h := contDiffOn_freqTrInv_curve hT
      (c := fun τ ξ => pressureSymbol (F τ) ξ • unitVec)
      (fun t ht k => memLp_pressure_unitVec hF hs ht k) (h2 T hT F hF hd hs)
    have h' := firstReal.contDiff.comp_contDiffOn h
    refine h'.congr fun z _ => ?_
    exact physScalar_eq_firstReal _ _
  · intro t ht x
    have htc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have h := hasDerivAt_freqTrInv_curve (k := 0) ht (fun τ hτ => memLp_weight_of_curve hF hτ 0)
      (memLp_powerTimeDeriv' hα0 hα2 hF hs htc 0) (hder 0 t htc) x
    exact realVec.hasFDerivAt.comp_hasDerivAt t h
  · intro t ht
    exact ⟨integrable_of_memLp_weight (memLp_powerTimeDeriv' hα0 hα2 hF hs ht 0),
      integrable_of_memLp_weight (memLp_advectionSymbol (fun k => memLp_weight_of_curve hF ht k) 0),
      integrable_of_memLp_weight (memLp_powerSymbol' hα0 hα2 (memLp_weight_of_curve hF ht (0 + 3))),
      integrable_of_memLp_weight (memLp_gradPressure' hF hs ht 0).1⟩
  · intro t ht x
    exact h3 (F t) (memLp_weight_of_curve hF ht 3) x
  · intro t ht x
    exact gradientAt_physScalar (integrable_pressure' hF hs ht)
      (integrable_of_memLp_weight (memLp_gradPressure' hF hs ht 0).2) x

end Breakdown.SmoothFlow
