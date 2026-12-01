/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
public import PDE.Analysis.Complex.Definitions

/-!
# Derivatives of the inverse Fourier transform, bounded by a weighted `L¹` norm of the symbol

The derivative of order `j` of `physField f`, the real part of the inverse Fourier transform of `f`,
is bounded at every point by a constant times `∫ (1 + |ξ|)^j |f(ξ)| dξ`.
`Breakdown.FarField.physFieldDerivBound_holds` proves this proposition, `PhysFieldDerivBound`, in
the form `‖∇ʲ (physField f)(y)‖ ≤ C ‖toWeightL1 j f‖`, with `C` depending on `j` only. Here `f` is
integrable for the measure `(1 + ‖ξ‖)^j dξ`. `Breakdown.FarField.smoothFieldOfOrbit_holds` of
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed` uses it, as a hypothesis of
`OrbitDerivBoundOfSymbolCurve`.

## Motivation

The field of an orbit is `physField f`, the real part of the inverse Fourier transform of a
symbol `f`. Uniform bounds of its derivatives are read from the symbol: the derivative of
order `j` at any point is bounded by a constant times the integral of `(1 + |ξ|)^j |f(ξ)|`.
This is the proposition `PhysFieldDerivBound`. It serves the regularity of an orbit in the
proof that a weak profile gives a profile, on the way from a cell system to the statement on
the torus (question `unforced`).

## The idea

A derivative of the Fourier integral in `y` brings down a factor `2πi ξ` under the integral.
If `(1 + |v|)^j |g(v)|` is integrable, the transform of `g` is `j` times continuously
differentiable and the norm of its derivative of order `j` is at most
`(2π)^j ∫ (1 + |v|)^j |g(v)| dv`. The field `physField f` is a bounded real linear map applied
to the Fourier transform of `v ↦ f(-v)`, and the weighted integral of `f` is the norm of `f` in
the weighted `L¹` space.

## Main results

* **general lemma** `Breakdown.FarField.physFieldDerivBound_holds`: the proposition
  `PhysFieldDerivBound`. For every `j` there is `C` such that for every `f` that is integrable
  for the measure `(1 + ‖ξ‖)^j dξ` and every `y`,
  `‖∇ʲ (physField f)(y)‖ ≤ C ‖toWeightL1 j f‖`.
* **general lemma** `Breakdown.FarField.Internal.norm_iteratedFDeriv_fourier_le`: for a measurable
  `g` with `(1 + ‖v‖)^j ‖g v‖` integrable, the derivative of order `j` of the Fourier
  transform of `g` has norm at most `(2π)^j ∫ (1 + ‖v‖)^j ‖g v‖ dv` at every point.
* **general lemma** `Breakdown.FarField.Internal.integral_weighted_eq_norm`: for `f` in the weighted
  `L¹` space, `∫ (1 + ‖ξ‖)^k ‖f ξ‖ dξ = ‖toWeightL1 k f‖`.
* **general lemma** `Breakdown.FarField.Internal.physField_eq_realVec_comp`: `physField f` is
  `realVec` composed with the Fourier transform of `v ↦ f(-v)`.

There are 4 further lemmas on the weighted measure.

## Relations

`Breakdown.FarField.PhysFieldDerivBound` is defined in
`NavierStokes.Unforced.CertTorus.RegularStatements`; `Breakdown.SmoothFlow.physField` in
`NavierStokes.Unforced.Uniqueness.RegDefs` and `Breakdown.SmoothFlow.toWeightL1` in
`NavierStokes.Unforced.Uniqueness.RegCurve`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`, as a hypothesis of
`Breakdown.FarField.OrbitDerivBoundOfSymbolCurve`.

## What stays open

Nothing: the bound is a general lemma on the Fourier transform on `ℝ³`, proved as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal FourierTransform Topology

noncomputable section

namespace Breakdown.FarField

open Freq SmoothFlow

namespace Internal

theorem lintegral_weighted_norm (k : ℕ) (f : Space → Coef) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k * ‖f ξ‖) = ∫⁻ ξ, ‖f ξ‖ₑ ∂weightL1Measure k := by
  rw [SmoothFlow.lintegral_weightL1Measure]
  refine lintegral_congr fun ξ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]

theorem integrable_weighted {k : ℕ} {f : Space → Coef} (hf : MemLp f 1 (weightL1Measure k)) :
    Integrable (fun ξ => (1 + ‖ξ‖) ^ k * ‖f ξ‖) volume := by
  have hm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable.mono_ac (SmoothFlow.volume_ac_weightL1 k)
  refine ⟨(Continuous.aestronglyMeasurable (by fun_prop)).mul hm.norm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ξ => by positivity),
    lintegral_weighted_norm, ← eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  exact hf.eLpNorm_lt_top

/-- For `f` in the weighted `L¹` space, `∫ (1 + ‖ξ‖)^k ‖f ξ‖ dξ = ‖toWeightL1 k f‖`. -/
theorem integral_weighted_eq_norm {k : ℕ} {f : Space → Coef} (hf : MemLp f 1 (weightL1Measure k)) :
    ∫ ξ, (1 + ‖ξ‖) ^ k * ‖f ξ‖ = ‖toWeightL1 k f‖ := by
  have ht : toWeightL1 k f = hf.toLp f := by
    unfold toWeightL1
    rw [dite_eq_left hf]
  rw [ht, Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, ← lintegral_weighted_norm,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ξ => by positivity)
      ((integrable_weighted hf).aestronglyMeasurable)]

/-- `physField f` is `realVec` composed with the Fourier transform of `v ↦ f(-v)`. -/
theorem physField_eq_realVec_comp (f : Space → Coef) :
    physField f = realVec ∘ 𝓕 (fun v => f (-v)) := by
  funext y
  simp only [physField, Function.comp_apply]
  rw [fourierInv_eq_fourier_comp_neg]

/-- The derivative of order `j` of the Fourier transform of `g` has norm at most
`(2π)^j ∫ (1 + ‖v‖)^j ‖g v‖ dv` at every point. Here `g` is measurable and `(1 + ‖v‖)^j ‖g v‖` is
integrable. -/
theorem norm_iteratedFDeriv_fourier_le {j : ℕ} {g : Space → Coef}
    (hg : AEStronglyMeasurable g volume) (hI : Integrable (fun v => (1 + ‖v‖) ^ j * ‖g v‖) volume)
    (y : Space) :
    ‖iteratedFDeriv ℝ j (𝓕 g) y‖ ≤ (2 * π) ^ j * ∫ v, (1 + ‖v‖) ^ j * ‖g v‖ := by
  have hint : ∀ n : ℕ, (n : ℕ∞) ≤ (j : ℕ∞) → Integrable (fun v : Space => ‖v‖ ^ n * ‖g v‖) volume := by
    intro n hn
    have hnj : n ≤ j := by exact_mod_cast hn
    refine hI.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg.norm)
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    calc ‖v‖ ^ n ≤ (1 + ‖v‖) ^ n := by gcongr; linarith
      _ ≤ (1 + ‖v‖) ^ j := pow_le_pow_right₀ (by linarith [norm_nonneg v]) hnj
  rw [Real.iteratedFDeriv_fourier hint hg le_rfl, Real.fourier_eq]
  calc ‖∫ v, 𝐞 (-inner ℝ v y) • VectorFourier.fourierPowSMulRight (innerSL ℝ) g v j‖
      ≤ ∫ v, ‖𝐞 (-inner ℝ v y) • VectorFourier.fourierPowSMulRight (innerSL ℝ) g v j‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ v, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) g v j‖ := by
        simp_rw [Circle.norm_smul]
    _ ≤ ∫ v, (2 * π) ^ j * ((1 + ‖v‖) ^ j * ‖g v‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun v => norm_nonneg _)
          (hI.const_mul _) (Eventually.of_forall fun v => ?_)
        refine (VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ) g v j).trans ?_
        have h1 : ‖innerSL ℝ (E := Space)‖ ≤ 1 := norm_innerSL_le _
        have h2 : ‖v‖ ^ j ≤ (1 + ‖v‖) ^ j := by gcongr; linarith
        calc (2 * π * ‖innerSL ℝ (E := Space)‖) ^ j * ‖v‖ ^ j * ‖g v‖
            ≤ (2 * π * 1) ^ j * (1 + ‖v‖) ^ j * ‖g v‖ := by gcongr
          _ = (2 * π) ^ j * ((1 + ‖v‖) ^ j * ‖g v‖) := by ring
    _ = (2 * π) ^ j * ∫ v, (1 + ‖v‖) ^ j * ‖g v‖ := integral_const_mul _ _

end Internal

open Internal in
/-- The proposition `PhysFieldDerivBound`. For every `j` there is `C` such that for every `f` that
is integrable for the measure `(1 + ‖ξ‖)^j dξ` and every `y`,
`‖∇ʲ (physField f)(y)‖ ≤ C ‖toWeightL1 j f‖`. -/
theorem physFieldDerivBound_holds : PhysFieldDerivBound := by
  intro j
  refine ⟨‖realVec‖ * (2 * π) ^ j, fun f hf y => ?_⟩
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable.mono_ac (SmoothFlow.volume_ac_weightL1 j)
  have hneg : MeasurePreserving (fun v : Space => -v) volume volume :=
    Measure.measurePreserving_neg volume
  have hgm : AEStronglyMeasurable (fun v => f (-v)) volume := hfm.comp_measurePreserving hneg
  have hfI := integrable_weighted hf
  have hgI : Integrable (fun v : Space => (1 + ‖v‖) ^ j * ‖f (-v)‖) volume := by
    have := hneg.integrable_comp_of_integrable hfI
    simpa [Function.comp_def, norm_neg] using this
  have hgeq : ∫ v : Space, (1 + ‖v‖) ^ j * ‖f (-v)‖ = ∫ v, (1 + ‖v‖) ^ j * ‖f v‖ := by
    have := integral_neg_eq_self (fun v : Space => (1 + ‖v‖) ^ j * ‖f v‖) volume
    simpa [norm_neg] using this
  have hcd : ContDiff ℝ (j : ℕ∞) (𝓕 (fun v => f (-v))) := by
    refine Real.contDiff_fourier fun n hn => ?_
    have hnj : n ≤ j := by exact_mod_cast hn
    refine hgI.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hgm.norm)
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    calc ‖v‖ ^ n ≤ (1 + ‖v‖) ^ n := by gcongr; linarith
      _ ≤ (1 + ‖v‖) ^ j := pow_le_pow_right₀ (by linarith [norm_nonneg v]) hnj
  rw [physField_eq_realVec_comp]
  calc ‖iteratedFDeriv ℝ j (realVec ∘ 𝓕 (fun v => f (-v))) y‖
      ≤ ‖realVec‖ * ‖iteratedFDeriv ℝ j (𝓕 (fun v => f (-v))) y‖ :=
        realVec.norm_iteratedFDeriv_comp_left hcd.contDiffAt (by exact_mod_cast le_rfl)
    _ ≤ ‖realVec‖ * ((2 * π) ^ j * ∫ v, (1 + ‖v‖) ^ j * ‖f (-v)‖) := by
        gcongr
        exact norm_iteratedFDeriv_fourier_le hgm hgI y
    _ = ‖realVec‖ * (2 * π) ^ j * ‖toWeightL1 j f‖ := by
        rw [hgeq, integral_weighted_eq_norm hf]
        ring

end Breakdown.FarField
