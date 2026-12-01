/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart1
public import PDE.Analysis.Complex.Definitions

/-!
# The pressure symbol of a solenoidal symbol equals its bilinear form almost everywhere

The pressure symbol is defined from the advection symbol with a division by `|ξ|²`, while the bounds
are proved for a bilinear expression.
`Breakdown.SmoothFlow.PressureSingle.Internal.pressureSymbol_ae_eq` shows that the two agree: for a
solenoidal symbol `f` that is integrable for `(1 + |ξ|) dξ`,
`pressureSymbol f ξ = pressureBilinSymbol f f ξ` for almost every `ξ`. The reason is `η · f(η) = 0`,
which turns `(ξ - η) · f(η)` into `ξ · f(η)` inside the convolution.
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressure` and three modules of other folders use it,
among them `NavierStokes.Unforced.FracCert.DecayPressureRep`.

## Motivation

The pressure symbol is defined from the advection symbol, with a division by `|ξ|²`. The bounds
are proved for a bilinear expression without that division in its estimate. This module proves
that the two agree for almost every frequency. It serves the regularity step of the chain from a
profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The pressure symbol is `-(ξ · A(ξ)) / (2πi |ξ|²)`, where the advection symbol `A` has the
components `∑ⱼ ∫ fⱼ(η) 2πi (ξ - η)ⱼ fᵢ(ξ - η) dη`. So
`ξ · A(ξ) = 2πi ∫ ((ξ - η) · f(η)) (ξ · f(ξ - η)) dη`. Since `η · f(η) = 0` for a solenoidal
symbol, `(ξ - η) · f(η) = ξ · f(η)`, which gives `2πi ∫ (ξ · f(η)) (ξ · f(ξ - η)) dη`. Division by
`2πi |ξ|²` gives the bilinear form. The integrals converge for almost every `ξ` when `f` is
integrable for the weight `1 + |ξ|`.

## Main results

* **general lemma** `Breakdown.SmoothFlow.PressureSingle.Internal.pressureSymbol_ae_eq`: for a
  solenoidal symbol `f` that is integrable for `(1 + |ξ|) dξ`, the pressure symbol of `f` equals
  the bilinear pressure symbol of `f` with itself for almost every `ξ`.
* **general lemma** `Breakdown.SmoothFlow.PressureSingle.Internal.ae_advTerm_lt_top`: for such an
  `f`, `∫ |f(η)| |ξ - η| |f(ξ - η)| dη` is finite for almost every `ξ`.
* **general lemma** `Breakdown.SmoothFlow.PressureSingle.Internal.integrable_advTerm'`: where that
  integral is finite, each integrand of the advection symbol is integrable.

## Relations

Uses the definitions and convolution bounds of
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart1`. The first lemma is used by
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressure`,
`NavierStokes.Unforced.CertTorus.WienerSolution`, `NavierStokes.Unforced.Frac.RegPowerPressure`
and `NavierStokes.Unforced.FracCert.DecayPressureRep`.

The module uses the shared lemma `Breakdown.Freq.norm_advTerm_le` of
`NavierStokes.Unforced.FreqTr.Basic`.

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

namespace PressureSingle.Internal

/-- If `f` is measurable up to a null set and `∫ |f(η)| |ξ - η| |f(ξ - η)| dη` is finite, then
`η ↦ fⱼ(η) 2πi (ξ - η)ⱼ fᵢ(ξ - η)` is integrable for all `i`, `j`. These are the integrands of the
advection symbol of `f` at `ξ`. -/
theorem integrable_advTerm' {f : Space → Coef} (hm : AEStronglyMeasurable f volume) {ξ : Space}
    (hξ : ∫⁻ η, ‖f η‖ₑ * (‖ξ - η‖ₑ * ‖f (ξ - η)‖ₑ) < ⊤) (i j : Fin 3) :
    Integrable (fun η => f η j * (2 * (π : ℂ) * Complex.I * (((ξ - η) j : ℝ) : ℂ) * f (ξ - η) i)) := by
  have m1 : AEStronglyMeasurable (fun η => f η j) volume :=
    (by fun_prop : Continuous fun z : Coef => z j).comp_aestronglyMeasurable hm
  have m3 : AEStronglyMeasurable (fun η => f (ξ - η) i) volume :=
    (by fun_prop : Continuous fun z : Coef => z i).comp_aestronglyMeasurable (aesm_shift hm ξ)
  have m2 : AEStronglyMeasurable (fun η : Space => 2 * (π : ℂ) * Complex.I * (((ξ - η) j : ℝ) : ℂ)) volume :=
    (by fun_prop : Continuous fun η : Space => 2 * (π : ℂ) * Complex.I * (((ξ - η) j : ℝ) : ℂ)).aestronglyMeasurable
  refine ⟨m1.mul (m2.mul m3), ?_⟩
  show ∫⁻ η, ‖f η j * (2 * (π : ℂ) * Complex.I * (((ξ - η) j : ℝ) : ℂ) * f (ξ - η) i)‖ₑ < ⊤
  have hb : ∀ η, ‖f η j * (2 * (π : ℂ) * Complex.I * (((ξ - η) j : ℝ) : ℂ) * f (ξ - η) i)‖ₑ ≤
      ENNReal.ofReal (2 * π) * (‖f η‖ₑ * (‖ξ - η‖ₑ * ‖f (ξ - η)‖ₑ)) := by
    intro η
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (Freq.norm_advTerm_le _ _ _ i j)
  refine lt_of_le_of_lt (lintegral_mono hb) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξ

/-- For a symbol `f` that is integrable for `(1 + |ξ|) dξ` (`weightedVolume 1`),
`∫ |f(η)| |ξ - η| |f(ξ - η)| dη` is finite for almost every `ξ`. -/
theorem ae_advTerm_lt_top {f : Space → Coef} (hf : MemLp f 1 (weightedVolume 1)) :
    ∀ᵐ ξ ∂(volume : Measure Space), ∫⁻ η, ‖f η‖ₑ * (‖ξ - η‖ₑ * ‖f (ξ - η)‖ₑ) < ⊤ := by
  have hm := aesm_of_memLp hf
  have ha := hm.eNorm
  have hb : AEMeasurable (fun η : Space => ‖η‖ₑ * ‖f η‖ₑ) volume :=
    measurable_id.eNorm.aemeasurable.mul ha
  refine ae_lt_top' (aemeasurable_conv ha hb).aemeasurable ?_
  have e := lintegral_conv _ _ ha hb
  rw [e]
  refine ENNReal.mul_ne_top (lintegral_enorm_lt_top' hf).ne
    (lt_of_le_of_lt (lintegral_mono fun η => ?_) (lintegral_enorm_lt_top hf)).ne
  gcongr
  rw [← ofReal_norm, pow_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- For a solenoidal symbol `f` that is integrable for `(1 + |ξ|) dξ`,
`pressureSymbol f ξ = pressureBilinSymbol f f ξ` for almost every `ξ`. Solenoidal
(`IsSolenoidalSymbol`) means that `ξ · f(ξ) = 0` and `f(-ξ) = conj f(ξ)` for all `ξ`. -/
theorem pressureSymbol_ae_eq {f : Space → Coef} (hf : MemLp f 1 (weightedVolume 1))
    (hsol : IsSolenoidalSymbol f) :
    ∀ᵐ ξ ∂(volume : Measure Space), pressureSymbol f ξ = pressureBilinSymbol f f ξ := by
  have hm := aesm_of_memLp hf
  filter_upwards [ae_advTerm_lt_top hf] with ξ hξ
  have hT := integrable_advTerm' hm hξ
  have hA : ∀ i, advectionSymbol f ξ i = ∑ j, ∫ η,
      f η j * (2 * (π : ℂ) * Complex.I * (((ξ - η) j : ℝ) : ℂ) * f (ξ - η) i) := by
    intro i
    rfl
  have hsum : ∑ i, ((ξ i : ℝ) : ℂ) * advectionSymbol f ξ i =
      ∫ η, 2 * (π : ℂ) * Complex.I * (freqDot ξ (f η) * freqDot ξ (f (ξ - η))) := by
    simp_rw [hA, Finset.mul_sum, ← integral_const_mul]
    rw [Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j _ => (hT i j).const_mul _)).symm)]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hT i j).const_mul _))]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    have hs := (hsol η).1
    simp only [freqDot, Fin.sum_univ_three, PiLp.sub_apply, Complex.ofReal_sub] at hs ⊢
    linear_combination (-(2 * (π : ℂ) * Complex.I) * (((ξ 0 : ℝ) : ℂ) * f (ξ - η) 0 +
      ((ξ 1 : ℝ) : ℂ) * f (ξ - η) 1 + ((ξ 2 : ℝ) : ℂ) * f (ξ - η) 2)) * hs
  have h2 : (2 * (π : ℂ) * Complex.I) ≠ 0 := by simp [pi_ne_zero]
  show -(∑ i, ((ξ i : ℝ) : ℂ) * advectionSymbol f ξ i) / (2 * (π : ℂ) * Complex.I * (((‖ξ‖ ^ 2 : ℝ)) : ℂ)) =
    -∫ η, (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * (freqDot ξ (f η) * freqDot ξ (f (ξ - η)))
  rw [hsum, integral_const_mul, integral_const_mul, neg_div, mul_div_mul_left _ _ h2, Complex.ofReal_inv,
    div_eq_inv_mul]

end PressureSingle.Internal

end Breakdown.SmoothFlow
