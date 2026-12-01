/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSymbol
public import PDE.Analysis.Complex.Definitions

/-!
# The Fourier transform of `(-Δ)^α φ` as an integral over the increment

## Motivation

The symbol of `(-Δ)^α` is found by taking the Fourier transform in `x` of an integral over
`z`. This module does the exchange of the two integrals. It serves the symbol of the
operator, in the analogue with fractional dissipation (question `unforced`). The cell layer
of the unforced equations also reaches it.

## The idea

For a Schwartz field `φ`, the transform of `(-Δ)^α φ` at `ξ` is `c_α⁻¹` times the double
integral of `e^{-2πi x·ξ} |z|^{-(3+2α)} R_φ(x, z)` over `x` and `z`, with `R_φ` the
second-order remainder. The integrand is integrable on the product
(`RemainderProductIntegrableStatement`) and continuous, so Fubini's theorem applies. The
inner integral over `x` is the transform of the remainder at a fixed `z`, which is
`phaseRemainder ξ z` times `φ̂(ξ)` (`RemainderTransformStatement`). The kernel times
`phaseRemainder ξ z` is `symbolIntegrand α ξ z`.

## Main results

* **all** `Breakdown.symbolExchange_of`: `RemainderTransformStatement` and
  `RemainderProductIntegrableStatement` imply `SymbolExchangeStatement`: for `1 < α < 3/2`, a
  Schwartz field `φ` and every `ξ`, the Fourier transform of `(-Δ)^α φ` at `ξ` equals
  `c_α⁻¹ (∫ symbolIntegrand α ξ z dz) φ̂(ξ)`.
* **general lemma** `Breakdown.FracInternal.inner_step`: under `RemainderTransformStatement`, the
  integral over `x` of the phase times the kernel times the complexified remainder is
  `symbolIntegrand α ξ z • φ̂(ξ)`.
* **general lemma** `Breakdown.FracInternal.integrable_product`: if the kernel times the norm of the
  remainder is integrable on the product, so is the integrand with the phase.
* **general lemma** `Breakdown.FracInternal.continuous_remainder`: for a Schwartz field the
  remainder is continuous in `(x, z)`.

The other 3 public declarations say that complexification of a vector is a linear isometry.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StOperator` and
`NavierStokes.Unforced.Frac.StSymbol`. The theorem is closed in
`NavierStokes.Unforced.Frac.OpExports` as `Breakdown.symbolExchange`;
`continuous_remainder` is also used by `NavierStokes.Unforced.Frac.NNiceField`.

## What stays open

The two statements are hypotheses of this module; `Breakdown.remainderTransform` and
`Breakdown.remainderProductIntegrable` prove them.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Real
open scoped ContDiff FourierTransform RealInnerProductSpace

noncomputable section

namespace Breakdown

namespace FracInternal

open Freq

def complexifyIsom : Space →ₗᵢ[ℝ] Coef :=
  ⟨complexifyVec.toLinearMap, Freq.norm_complexifyVec_eq⟩

theorem complexifyIsom_apply (z : Space) : complexifyIsom z = complexifyVec z := rfl

theorem continuous_remainder (φ : SchwartzMap Space Space) :
    Continuous (fun p : Space × Space => secondOrderRemainder φ p.1 p.2) := by
  have h1 : Continuous (fun x => fderiv ℝ φ x) := (φ.smooth 1).continuous_fderiv (by simp)
  have h2 : Continuous (fun x => iteratedFDeriv ℝ 2 φ x) :=
    (φ.smooth 2).continuous_iteratedFDeriv le_rfl
  unfold secondOrderRemainder
  fun_prop

theorem integrable_product (α : ℝ) (φ : SchwartzMap Space Space) (ξ : Space)
    (h : Integrable (fun p : Space × Space => ‖p.2‖ ^ (-(3 + 2 * α)) * ‖secondOrderRemainder φ p.1 p.2‖)
      (volume.prod volume)) :
    Integrable (Function.uncurry fun (x z : Space) =>
      Complex.exp (↑(-2 * π * ⟪x, ξ⟫) * Complex.I) •
        (‖z‖ ^ (-(3 + 2 * α)) • complexifyVec (secondOrderRemainder φ x z)))
      (volume.prod volume) := by
  refine h.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · have hE : Continuous (fun p : Space × Space => Complex.exp (↑(-2 * π * ⟪p.1, ξ⟫) * Complex.I)) := by
      fun_prop
    have hK : Measurable (fun p : Space × Space => ‖p.2‖ ^ (-(3 + 2 * α))) :=
      (measurable_norm.comp measurable_snd).pow_const _
    have hR : Continuous (fun p : Space × Space => complexifyVec (secondOrderRemainder φ p.1 p.2)) :=
      complexifyVec.continuous.comp (continuous_remainder φ)
    exact hE.aestronglyMeasurable.smul (hK.aestronglyMeasurable.smul hR.aestronglyMeasurable)
  · obtain ⟨x, z⟩ := p
    simp only [Function.uncurry_apply_pair]
    rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Freq.norm_complexifyVec_eq,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

theorem inner_step (h1 : RemainderTransformStatement) (α : ℝ) (φ : SchwartzMap Space Space)
    (ξ z : Space) :
    ∫ x : Space, Complex.exp (↑(-2 * π * ⟪x, ξ⟫) * Complex.I) •
        (‖z‖ ^ (-(3 + 2 * α)) • complexifyVec (secondOrderRemainder φ x z)) =
      symbolIntegrand α ξ z • 𝓕 (fun x => complexifyVec (φ x)) ξ := by
  simp_rw [smul_comm (Complex.exp _) (‖z‖ ^ (-(3 + 2 * α)) : ℝ)]
  rw [integral_smul, ← Real.fourier_eq', h1 φ z ξ, symbolIntegrand, ← phaseRemainder,
    ← Complex.coe_smul, smul_smul]

end FracInternal

open FracInternal Freq

theorem symbolExchange_of (h1 : RemainderTransformStatement) (h2 : RemainderProductIntegrableStatement) :
    SymbolExchangeStatement := by
  intro α hα hα' φ ξ
  have hI := integrable_product α φ ξ (h2 α hα hα' φ)
  rw [Real.fourier_eq']
  have hA : ∀ x : Space, Complex.exp (↑(-2 * π * ⟪x, ξ⟫) * Complex.I) •
      complexifyVec (fractionalPowerAt α φ x) =
      (fractionalNormalizer α)⁻¹ • ∫ z : Space, Complex.exp (↑(-2 * π * ⟪x, ξ⟫) * Complex.I) •
        (‖z‖ ^ (-(3 + 2 * α)) • complexifyVec (secondOrderRemainder φ x z)) := by
    intro x
    rw [fractionalPowerAt, map_smul, ← complexifyIsom_apply, ← LinearIsometry.integral_comp_comm,
      integral_smul, smul_comm]
    simp_rw [LinearIsometry.map_smul, complexifyIsom_apply]
  simp_rw [hA]
  rw [integral_smul, integral_integral_swap hI]
  simp_rw [inner_step h1]
  rw [integral_smul_const, Complex.coe_smul]

end Breakdown
