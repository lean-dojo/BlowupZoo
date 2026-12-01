/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StWeakRegular
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxDeriv
public import PDE.Analysis.Complex.Definitions

/-!
# A symbol with all `L¹` moments has a smooth field with bounded derivatives

## Motivation

The regularity of a weak rotating profile is read off its Fourier symbol. This module proves
the step from the symbol to the field: if `(1 + |ξ|)ʲ |f(ξ)|` is integrable for every `j`, the
inverse Fourier transform of `f` is smooth and all its derivatives are bounded. It serves the
step "a weak rotating profile is a profile" of the analogue with fractional dissipation
(question `unforced`).

## The idea

Under these moment conditions one may differentiate the Fourier integral any number of times
under the integral sign. The derivative of order `j` is the Fourier integral of the symbol
times a factor of size `(2π|ξ|)ʲ`, so its norm is at most the integral of the norm of that
integrand, a constant that does not depend on the point. The field is the real part of the
inverse transform.

## Main results

* **general lemma** `Breakdown.FracCert.fieldSmoothOfMoments`: for every symbol `f : ℝ³ → ℂ³` with
  `HasAllSymbolL1Moments f`, the field `physField f` is smooth and for each `j` there is `C`
  with `‖∇ʲ(physField f)(y)‖ ≤ C` for all `y` (`FieldSmoothOfMomentsStatement`). The statement
  also assumes `f(-ξ) = conj f(ξ)`, which the proof does not use.

The other 2 declarations are private.

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCert.StWeakRegular`; `physField` comes
from `NavierStokes.Unforced.Uniqueness.RegDefs`, and the module imports
`NavierStokes.Unforced.Uniqueness.RegPhysAuxDeriv`. The theorem is used by
`NavierStokes.Unforced.FracCert.Main`, `NavierStokes.Unforced.FracCert.DecayFixedPoint`,
`NavierStokes.Unforced.FracCert.FarFieldGradientFree` and
`NavierStokes.Unforced.FracCert.FarFieldPairing`.

## What stays open

Nothing: the lemma is proved for all symbols with all `L¹` moments.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

private theorem moment_integrable {f : Space → Coef} (hf : HasAllSymbolL1Moments f) (n : ℕ) :
    Integrable (fun v : Space => ‖v‖ ^ n * ‖f v‖) := by
  have h0 : AEStronglyMeasurable (fun v : Space => ‖f v‖) volume := by
    simpa using (hf 0).aestronglyMeasurable
  refine (hf n).mono' ((continuous_norm.pow n).aestronglyMeasurable.mul h0) ?_
  refine Filter.Eventually.of_forall (fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr
  linarith [norm_nonneg v]

private theorem inverse_transform_eq_integral (f : Space → Coef) :
    𝓕⁻ f = VectorFourier.fourierIntegral 𝐞 volume
      (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).toLinearMap₁₂ f :=
  funext (Breakdown.SmoothFlow.Internal.freqTrInv_eq_integral f)

theorem fieldSmoothOfMoments : FieldSmoothOfMomentsStatement := by
  intro f hf _
  have hm : ∀ n : ℕ, n ≤ (⊤ : ℕ∞) → Integrable (fun v : Space => ‖v‖ ^ n * ‖f v‖) :=
    fun n _ => moment_integrable hf n
  have hF : ContDiff ℝ (⊤ : ℕ∞) (𝓕⁻ f) := by
    rw [inverse_transform_eq_integral]
    exact VectorFourier.contDiff_fourierIntegral _ hm
  have hP : physField f = fun x => realVec (𝓕⁻ f x) := rfl
  refine ⟨?_, fun j => ?_⟩
  · rw [hP]
    exact realVec.contDiff.comp hF
  · by_cases hi : Integrable f
    · refine ⟨‖realVec‖ * ∫ v, ‖VectorFourier.fourierPowSMulRight
          (-innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ) f v j‖, fun y => ?_⟩
      rw [hP]
      refine (realVec.norm_iteratedFDeriv_comp_left (hF.contDiffAt) ?_).trans ?_
      · exact_mod_cast le_top
      · gcongr
        rw [inverse_transform_eq_integral, VectorFourier.iteratedFDeriv_fourierIntegral _ hm hi.1
          (by exact_mod_cast le_top)]
        exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    · have h0 : 𝓕⁻ f = 0 := by
        rw [inverse_transform_eq_integral]
        ext w : 1
        simp only [VectorFourier.fourierIntegral, Pi.zero_apply]
        exact integral_undef (fun h => hi ((Real.fourierIntegral_convergent_iff' (-innerSL ℝ) w).1 h))
      refine ⟨0, fun y => ?_⟩
      have h1 : physField f = 0 := by
        rw [hP, h0]
        ext x
        simp
      rw [h1]
      simp

end Breakdown.FracCert
