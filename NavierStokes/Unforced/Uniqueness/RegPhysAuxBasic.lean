/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegCurve
public import PDE.Analysis.Complex.Definitions

/-!
# The symbols of the Laplacian and of the pressure gradient, and the momentum identity

On the Fourier side the momentum equation is an identity between four symbols at each frequency.
`Breakdown.SmoothFlow.timeDerivSymbol_add_advectionSymbol` is that identity: for every symbol `f`
and every `ξ`, the time derivative symbol `-4π² |ξ|² f + N(f)` plus the advection symbol equals the
Laplacian symbol `-4π² |ξ|² f` minus the pressure gradient symbol `2πi p̂(ξ) ξ`. The last two are
the definitions `Breakdown.SmoothFlow.sspSymbol` and `Breakdown.SmoothFlow.gradPressureSymbol`, and
most of the other lemmas are on the weighted measures `(1 + |ξ|)ᵏ dξ`.
`NavierStokes.Unforced.Uniqueness.RegPhys` and `NavierStokes.Unforced.Frac.RegPowerSolution` use the
identity.

## Motivation

On the Fourier side the momentum equation is an identity between four symbols. This module defines
the symbols of the Laplacian and of the pressure gradient, proves the identity, and collects basic
facts about the weighted `L¹` spaces. It serves the regularity step of the chain from a profile to
the breakdown on `ℝ³` (question `unforced`).

## The idea

The time derivative of a solution has the symbol `-4π² |ξ|² f + N(f)`, where `N(f)` is minus the
projection `P(ξ)` of the advection symbol `A`. The part of `A` along `ξ` is
`|ξ|⁻² (ξ · A) ξ`, and the pressure symbol is defined so that `2πi p̂(ξ) ξ` is minus this part.
Hence `-4π² |ξ|² f + N(f) + A = -4π² |ξ|² f - 2πi p̂ ξ` at every frequency, which is the momentum
equation. The remaining lemmas say that the weighted measures `(1 + |ξ|)ᵏ dξ` and Lebesgue
measure have the same null sets, and that the physical field is additive on integrable symbols.

## Main results

* **definition** `Breakdown.SmoothFlow.sspSymbol`: the symbol `-4π² |ξ|² f(ξ)` of the Laplacian.
* **definition** `Breakdown.SmoothFlow.gradPressureSymbol`: the symbol `2πi p̂(ξ) ξ` of the
  pressure gradient, with `p̂` the pressure symbol of `f`.
* **general lemma** `Breakdown.SmoothFlow.timeDerivSymbol_add_advectionSymbol`: for every symbol `f`
  and every `ξ`, the time derivative symbol plus the advection symbol equals the Laplacian symbol
  minus the pressure gradient symbol.
* **general lemma** `Breakdown.SmoothFlow.physField_add`, `Breakdown.SmoothFlow.physField_sub`: the
  physical field of a sum or difference of two integrable symbols is the sum or difference of
  the physical fields.
* **general lemma** `Breakdown.SmoothFlow.memLp_weight_iff`: a symbol that is measurable up to a
  null set is integrable for `(1 + |ξ|)ᵏ dξ` if and only if `∫ (1 + |ξ|)ᵏ |f| dξ` is finite.
* **all** `Breakdown.SmoothFlow.memLp_weight_of_curve`: along a curve that is continuous in every
  `Hᵐ` on `[0, T]`, each `F(t)` is integrable for every weight.
* **general lemma** `Breakdown.SmoothFlow.integrable_of_memLp_weight`: a symbol that is integrable
  for a weight is integrable.
* And 5 further lemmas on the weighted measures and on integrability.
* **general lemma** `Breakdown.SmoothFlow.memLp_weight_shift`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

Uses the definitions of `NavierStokes.Unforced.Uniqueness.RegCurve`. Used by
`NavierStokes.Unforced.Uniqueness.RegPhysAuxDeriv`,
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressure`, `NavierStokes.Unforced.Uniqueness.RegPhys`,
and in other folders by `NavierStokes.Unforced.Frac.StSpaceReg`,
`NavierStokes.Unforced.FracCert.WeakRegular` and `NavierStokes.Unforced.CertTorus.WienerSolution`.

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

/-- The symbol `-4π² |ξ|² f(ξ)` of the Laplacian. -/
def sspSymbol (f : Space → Coef) (ξ : Space) : Coef :=
  -(((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) • f ξ

/-- The symbol `2πi p̂(ξ) ξ` of the pressure gradient, with `p̂` the pressure symbol of `f`. -/
def gradPressureSymbol (f : Space → Coef) (ξ : Space) : Coef :=
  (2 * (π : ℂ) * Complex.I * pressureSymbol f ξ) • freqVec ξ

/-- For every symbol `f` and every `ξ`, the time derivative symbol plus the advection symbol equals
the Laplacian symbol minus the pressure gradient symbol. -/
theorem timeDerivSymbol_add_advectionSymbol (f : Space → Coef) (ξ : Space) :
    timeDerivSymbol f ξ + advectionSymbol f ξ = sspSymbol f ξ - gradPressureSymbol f ξ := by
  have key : ((((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * ∑ i, ((ξ i : ℝ) : ℂ) * advectionSymbol f ξ i) • freqVec ξ =
      -((2 * (π : ℂ) * Complex.I * pressureSymbol f ξ) • freqVec ξ) := by
    by_cases h : ξ = 0
    · subst h
      simp [freqVec]
    · have hn : (‖ξ‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
      rw [← neg_smul]
      congr 1
      unfold pressureSymbol
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hn' : (((‖ξ‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hn
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      push_cast at hn' ⊢
      field_simp
  simp only [timeDerivSymbol, nonlinSymbol, divFreeC, sspSymbol, gradPressureSymbol]
  rw [key]
  abel

theorem physField_add {f g : Space → Coef} (hf : Integrable f) (hg : Integrable g) (x : Space) :
    physField (fun ξ => f ξ + g ξ) x = physField f x + physField g x := by
  simp only [physField, Real.fourierInv_eq, smul_add]
  rw [integral_add (Freq.integrable_char_smul hf x) (Freq.integrable_char_smul hg x), map_add]

theorem physField_sub {f g : Space → Coef} (hf : Integrable f) (hg : Integrable g) (x : Space) :
    physField (fun ξ => f ξ - g ξ) x = physField f x - physField g x := by
  simp only [physField, Real.fourierInv_eq, smul_sub]
  rw [integral_sub (Freq.integrable_char_smul hf x) (Freq.integrable_char_smul hg x), map_sub]

theorem aemeasurable_weight (k : ℕ) :
    AEMeasurable (fun ξ : Space => ENNReal.ofReal ((1 + ‖ξ‖) ^ k)) volume := by
  fun_prop

theorem weight_ac_volume (k : ℕ) : weightL1Measure k ≪ (volume : Measure Space) :=
  withDensity_absolutelyContinuous _ _

theorem lintegral_weight (k : ℕ) {g : Space → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∫⁻ ξ, g ξ ∂(weightL1Measure k) = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * g ξ := by
  rw [weightL1Measure, lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_weight k) hg]
  rfl

/-- A symbol `f` that is measurable up to a null set is integrable for `(1 + |ξ|)ᵏ dξ`
(`weightL1Measure k`) if and only if `∫ (1 + |ξ|)ᵏ |f| dξ` is finite. -/
theorem memLp_weight_iff {f : Space → Coef} {k : ℕ} (hf : AEStronglyMeasurable f volume) :
    MemLp f 1 (weightL1Measure k) ↔ ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ‖f ξ‖ₑ < ⊤ := by
  rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero, eLpNorm_one_eq_lintegral_eNorm, lintegral_weight k hf.eNorm]
  exact hf.mono_ac (weight_ac_volume k)

/-- Along a curve `F` that is continuous in every `Hᵐ` on `[0, T]`, each `F(t)` with `t` in `[0, T]`
is integrable for `(1 + |ξ|)ᵏ dξ`, for every `k`. -/
theorem memLp_weight_of_curve {T : ℝ} {F : ℝ → Space → Coef} (hF : ∀ m, IsHsCurve m F 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) : MemLp (F t) 1 (weightL1Measure k) := by
  obtain ⟨hm, hs⟩ := (hF (k + 2)).1 t ht
  obtain ⟨C, hC⟩ := weightedFreqL1_le k
  rw [memLp_weight_iff hm]
  refine lt_of_le_of_lt (hC (F t)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hs.ne

/-- A symbol `f` that is integrable for `(1 + |ξ|)ᵏ dξ` (`weightL1Measure k`), for some `k`, is
integrable for Lebesgue measure. -/
theorem integrable_of_memLp_weight {f : Space → Coef} {k : ℕ} (hf : MemLp f 1 (weightL1Measure k)) :
    Integrable f := by
  have hm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable.mono_ac (volume_ac_weightL1 k)
  refine ⟨hm, ?_⟩
  have h2 := (memLp_weight_iff hm).1 hf
  refine lt_of_le_of_lt (lintegral_mono fun ξ => ?_) h2
  refine le_mul_of_one_le_left bot_le ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  exact one_le_pow₀ (by linarith [norm_nonneg ξ])

end Breakdown.SmoothFlow

/-! ### Lemmas shared by several modules -/

namespace Breakdown.SmoothFlow

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal FourierTransform Topology in
/-- If `f : ℝ³ → ℂ³` is in `L¹` of the measure `weightL1Measure (k + j)`, then
`ξ ↦ (1 + ‖ξ‖) ^ j • f ξ` is in `L¹` of the measure `weightL1Measure k`. Both conditions say
that `∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ (k + j)) * ‖f ξ‖ₑ` is finite. -/
theorem memLp_weight_shift {f : Space → Coef} {k j : ℕ} (hf : MemLp f 1 (weightL1Measure (k + j))) :
    MemLp (fun ξ => ((1 + ‖ξ‖) ^ j : ℝ) • f ξ) 1 (weightL1Measure k) := by
  have hm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable.mono_ac (volume_ac_weightL1 _)
  have hm' : AEStronglyMeasurable (fun ξ => ((1 + ‖ξ‖) ^ j : ℝ) • f ξ) volume := by
    exact (Continuous.aestronglyMeasurable (f := fun ξ : Space => ((1 + ‖ξ‖) ^ j : ℝ))
      (by fun_prop)).smul hm
  rw [memLp_weight_iff hm']
  rw [memLp_weight_iff hm] at hf
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ξ => ?_)) hf
  have h0 : (0 : ℝ) ≤ 1 + ‖ξ‖ := by positivity
  rw [eNorm_smul, eNorm_of_nonneg (pow_nonneg h0 j), ← mul_assoc, ← ENNReal.ofReal_mul
    (pow_nonneg h0 k), pow_add]

end Breakdown.SmoothFlow
