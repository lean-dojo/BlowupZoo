/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegCurveAuxMeasure
public import PDE.Analysis.Complex.Definitions

/-!
# The bilinear form of the pressure symbol and convolution bounds with weights

The pressure symbol divides by `|ξ|²`, so to bound it in weighted `L¹` spaces we rewrite it as a
bilinear expression whose kernel is bounded. `Breakdown.SmoothFlow.pressureBilinSymbol` is that
expression, `-∫ |ξ|⁻² (ξ · f(η)) (ξ · g(ξ - η)) dη`, which is at most `9 ∫ |f(η)| |g(ξ - η)| dη` in
absolute value. The second tool is
`Breakdown.SmoothFlow.PressureSingle.Internal.lintegral_weight_conv_le`: the integral of a
convolution of nonnegative measurable functions against `(1 + |ξ|)ᵏ` is at most the product of the
weighted integrals of the factors. `NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart2` uses
both bounds.

## Motivation

The pressure symbol divides by `|ξ|²`. To bound it in weighted `L¹` spaces it is rewritten as a
bilinear expression in the symbol whose kernel is bounded. This module defines that expression and
proves the pointwise and convolution bounds. It serves the regularity step of the chain from a
profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The pair term is `|ξ|⁻² (ξ · z)(ξ · w)`, which is bilinear in `(z, w)` over the real numbers and
bounded by `9 |z| |w|`, uniformly in `ξ`. The bilinear pressure symbol of `f` and `g` is minus
the integral of the pair term of `f(η)` and `g(ξ - η)`, so it is at most
`9 (|f| ∗ |g|)(ξ)`. The weight is submultiplicative,
`(1 + |ξ|)ᵏ ≤ (1 + |η|)ᵏ (1 + |ξ - η|)ᵏ`, and the integral of a convolution of nonnegative
functions is the product of the integrals. Together these bound the weighted integral of a
convolution by the product of the weighted integrals.

## Main results

* **definition** `Breakdown.SmoothFlow.freqDot`, `Breakdown.SmoothFlow.pressurePairTerm`,
  `Breakdown.SmoothFlow.pressureBilinSymbol`: `ξ · z`, the pair term
  `|ξ|⁻² (ξ · z)(ξ · w)`, and `-∫ |ξ|⁻² (ξ · f(η)) (ξ · g(ξ - η)) dη`.
* **general lemma** `Breakdown.SmoothFlow.PressureSingle.Internal.norm_pairTerm_le`: the pair term
  is at most `9 |z| |w|`.
* **general lemma** `Breakdown.SmoothFlow.PressureSingle.Internal.enorm_pressureBilinSymbol_le`: the
  bilinear pressure symbol at `ξ` is at most `9 ∫ |f(η)| |g(ξ - η)| dη`.
* **general lemma** `Breakdown.SmoothFlow.PressureSingle.Internal.lintegral_weight_conv_le`:
  `∫ (1 + |ξ|)ᵏ (a ∗ b)(ξ) dξ ≤ (∫ (1 + |η|)ᵏ a)(∫ (1 + |η|)ᵏ b)`.
* **general lemma** `Breakdown.SmoothFlow.PressureSingle.Internal.ae_conv_lt_top`: for `f`, `g`
  integrable for the weight `k`, `(|f| ∗ |g|)(ξ)` is finite for almost every `ξ`.
* And 25 further lemmas: additivity and homogeneity of the pair term, measurability, and facts
  about the weighted measure.

## Relations

Uses the measure `Breakdown.SmoothFlow.weightedVolume` of
`NavierStokes.Unforced.Uniqueness.RegCurveAuxMeasure`. Used by
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart2`,
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart3` and
`NavierStokes.Unforced.FracCert.SmoothMomentStepSymbol`.

The module uses the shared lemmas `Breakdown.lintegral_conv` of
`NavierStokes.Unforced.Space.Measure`.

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

def freqDot (ξ : Space) (z : Coef) : ℂ := ∑ j, ((ξ j : ℝ) : ℂ) * z j

def pressurePairTerm (ξ : Space) (z w : Coef) : ℂ :=
  (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * (freqDot ξ z * freqDot ξ w)

def pressureBilinSymbol (f g : Space → Coef) (ξ : Space) : ℂ :=
  -∫ η, pressurePairTerm ξ (f η) (g (ξ - η))

namespace PressureSingle.Internal

theorem freqDot_add (ξ : Space) (z z' : Coef) : freqDot ξ (z + z') = freqDot ξ z + freqDot ξ z' := by
  simp [freqDot, mul_add, Finset.sum_add_distrib]

theorem freqDot_smul (ξ : Space) (r : ℝ) (z : Coef) : freqDot ξ (r • z) = (r : ℂ) * freqDot ξ z := by
  simp only [freqDot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, Complex.real_smul]
  ring

theorem pairTerm_add_left (ξ : Space) (z z' w : Coef) :
    pressurePairTerm ξ (z + z') w = pressurePairTerm ξ z w + pressurePairTerm ξ z' w := by
  simp only [pressurePairTerm, freqDot_add]
  ring

theorem pairTerm_add_right (ξ : Space) (z w w' : Coef) :
    pressurePairTerm ξ z (w + w') = pressurePairTerm ξ z w + pressurePairTerm ξ z w' := by
  simp only [pressurePairTerm, freqDot_add]
  ring

theorem pairTerm_smul_left (ξ : Space) (r : ℝ) (z w : Coef) :
    pressurePairTerm ξ (r • z) w = (r : ℂ) * pressurePairTerm ξ z w := by
  simp only [pressurePairTerm, freqDot_smul]
  ring

theorem pairTerm_smul_right (ξ : Space) (r : ℝ) (z w : Coef) :
    pressurePairTerm ξ z (r • w) = (r : ℂ) * pressurePairTerm ξ z w := by
  simp only [pressurePairTerm, freqDot_smul]
  ring

theorem continuous_pairTerm (ξ : Space) :
    Continuous (Function.uncurry (pressurePairTerm ξ)) := by
  unfold Function.uncurry pressurePairTerm freqDot
  fun_prop

theorem norm_freqDot_le (ξ : Space) (z : Coef) : ‖freqDot ξ z‖ ≤ 3 * (‖ξ‖ * ‖z‖) := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j ∈ (Finset.univ : Finset (Fin 3)), ‖((ξ j : ℝ) : ℂ) * z j‖ ≤ ‖ξ‖ * ‖z‖ := by
    intro j _
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (PiLp.norm_apply_le ξ j) (PiLp.norm_apply_le z j) (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum h).trans ?_
  simp

/-- The pair term `|ξ|⁻² (ξ · z)(ξ · w)` has norm at most `9 ‖z‖ ‖w‖`, for every `ξ`. -/
theorem norm_pairTerm_le (ξ : Space) (z w : Coef) :
    ‖pressurePairTerm ξ z w‖ ≤ 9 * (‖z‖ * ‖w‖) := by
  have hc : 0 ≤ (‖ξ‖ ^ 2)⁻¹ := by positivity
  have h1 : (‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ 1 := by
    rcases eq_or_ne (‖ξ‖ ^ 2) 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  unfold pressurePairTerm
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  calc (‖ξ‖ ^ 2)⁻¹ * (‖freqDot ξ z‖ * ‖freqDot ξ w‖)
      ≤ (‖ξ‖ ^ 2)⁻¹ * ((3 * (‖ξ‖ * ‖z‖)) * (3 * (‖ξ‖ * ‖w‖))) := by
        gcongr
        · exact norm_freqDot_le ξ z
        · exact norm_freqDot_le ξ w
    _ = 9 * ((‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2) * (‖z‖ * ‖w‖) := by ring
    _ ≤ 9 * 1 * (‖z‖ * ‖w‖) := by gcongr
    _ = 9 * (‖z‖ * ‖w‖) := by ring

theorem enorm_pairTerm_le (ξ : Space) (z w : Coef) :
    ‖pressurePairTerm ξ z w‖ₑ ≤ 9 * (‖z‖ₑ * ‖w‖ₑ) := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _), show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (norm_pairTerm_le ξ z w)

/-- The bilinear pressure symbol of `f` and `g` at `ξ` is at most `9 ∫ |f(η)| |g(ξ - η)| dη` in
norm, with the integral taken in `[0, ∞]`. The symbol is `-∫ |ξ|⁻² (ξ · f(η)) (ξ · g(ξ - η)) dη`. -/
theorem enorm_pressureBilinSymbol_le (f g : Space → Coef) (ξ : Space) :
    ‖pressureBilinSymbol f g ξ‖ₑ ≤ 9 * ∫⁻ η, ‖f η‖ₑ * ‖g (ξ - η)‖ₑ := by
  unfold pressureBilinSymbol
  rw [eNorm_neg]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_mono fun η => enorm_pairTerm_le ξ (f η) (g (ξ - η))

theorem conv_congr_mk {a b : Space → ℝ≥0∞} (ha : AEMeasurable a) (hb : AEMeasurable b) (ξ : Space) :
    ∫⁻ η, a η * b (ξ - η) = ∫⁻ η, ha.mk a η * hb.mk b (ξ - η) := by
  refine lintegral_congr_ae ?_
  have h2 : ∀ᵐ η ∂(volume : Measure Space), b (ξ - η) = hb.mk b (ξ - η) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume ξ).ae hb.ae_eq_mk
  filter_upwards [ha.ae_eq_mk, h2] with η h1 h2
  rw [h1, h2]

theorem aemeasurable_conv {a b : Space → ℝ≥0∞} (ha : AEMeasurable a) (hb : AEMeasurable b) :
    Measurable (fun ξ => ∫⁻ η, a η * b (ξ - η)) := by
  have : (fun ξ => ∫⁻ η, a η * b (ξ - η)) = fun ξ => ∫⁻ η, ha.mk a η * hb.mk b (ξ - η) :=
    funext (conv_congr_mk ha hb)
  rw [this]
  exact measurable_conv _ _ ha.measurable_mk hb.measurable_mk

theorem weight_le_mul (k : ℕ) (ξ η : Space) :
    ENNReal.ofReal ((1 + ‖ξ‖) ^ k) ≤
      ENNReal.ofReal ((1 + ‖η‖) ^ k) * ENNReal.ofReal ((1 + ‖ξ - η‖) ^ k) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ k)
  have h := norm_add_le η (ξ - η)
  rw [add_sub_cancel] at h
  nlinarith [norm_nonneg η, norm_nonneg (ξ - η)]

/-- For `a`, `b` on `ℝ³` with values in `[0, ∞]`, measurable up to a null set, `∫ (1 + |ξ|)ᵏ (a ∗
b)(ξ) dξ ≤ (∫ (1 + |η|)ᵏ a)(∫ (1 + |η|)ᵏ b)`. Here `(a ∗ b)(ξ) = ∫ a(η) b(ξ - η) dη`. -/
theorem lintegral_weight_conv_le (k : ℕ) {a b : Space → ℝ≥0∞} (ha : AEMeasurable a) (hb : AEMeasurable b) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ∫⁻ η, a η * b (ξ - η) ≤
      (∫⁻ η, ENNReal.ofReal ((1 + ‖η‖) ^ k) * a η) * ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖) ^ k) * b η := by
  rw [← lintegral_conv (a := fun η => ENNReal.ofReal ((1 + ‖η‖) ^ k) * a η)
    (b := fun η => ENNReal.ofReal ((1 + ‖η‖) ^ k) * b η)
    ((measurable_weight k).aemeasurable.mul ha) ((measurable_weight k).aemeasurable.mul hb)]
  refine lintegral_mono fun ξ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun η => ?_
  calc ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * (a η * b (ξ - η))
      ≤ (ENNReal.ofReal ((1 + ‖η‖) ^ k) * ENNReal.ofReal ((1 + ‖ξ - η‖) ^ k)) * (a η * b (ξ - η)) := by
        gcongr
        exact weight_le_mul k ξ η
    _ = ENNReal.ofReal ((1 + ‖η‖) ^ k) * a η * (ENNReal.ofReal ((1 + ‖ξ - η‖) ^ k) * b (ξ - η)) := by ring

theorem one_le_weight (k : ℕ) (ξ : Space) : 1 ≤ ENNReal.ofReal ((1 + ‖ξ‖) ^ k) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith [norm_nonneg ξ]))

theorem aesm_of_memLp {k : ℕ} {f : Space → Coef} (hf : MemLp f 1 (weightedVolume k)) :
    AEStronglyMeasurable f volume :=
  hf.aestronglyMeasurable.mono_ac (volume_ac k)

theorem eLpNorm_eq {k : ℕ} {f : Space → Coef} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 1 (weightedVolume k) = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ‖f ξ‖ₑ := by
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.mono_ac (weighted_ac k)), lintegral_weighted hf.eNorm]

theorem lintegral_enorm_lt_top {k : ℕ} {f : Space → Coef} (hf : MemLp f 1 (weightedVolume k)) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ‖f ξ‖ₑ < ⊤ := by
  rw [← eLpNorm_eq (aesm_of_memLp hf)]
  exact hf.eLpNorm_lt_top

theorem lintegral_enorm_lt_top' {k : ℕ} {f : Space → Coef} (hf : MemLp f 1 (weightedVolume k)) :
    ∫⁻ ξ, ‖f ξ‖ₑ < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun ξ => ?_) (lintegral_enorm_lt_top hf)
  calc ‖f ξ‖ₑ = 1 * ‖f ξ‖ₑ := (one_mul _).symm
    _ ≤ _ := by gcongr; exact one_le_weight k ξ

theorem aesm_shift {g : Space → Coef} (hg : AEStronglyMeasurable g volume) (ξ : Space) :
    AEStronglyMeasurable (fun η => g (ξ - η)) volume :=
  hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant volume ξ)

theorem integrable_pairTerm {f g : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) {ξ : Space} (hξ : ∫⁻ η, ‖f η‖ₑ * ‖g (ξ - η)‖ₑ < ⊤) :
    Integrable (fun η => pressurePairTerm ξ (f η) (g (ξ - η))) := by
  have hm : AEStronglyMeasurable (fun η => pressurePairTerm ξ (f η) (g (ξ - η))) volume :=
    (continuous_pairTerm ξ).comp_aestronglyMeasurable₂ hf (aesm_shift hg ξ)
  refine ⟨hm, ?_⟩
  show ∫⁻ η, ‖pressurePairTerm ξ (f η) (g (ξ - η))‖ₑ < ⊤
  refine lt_of_le_of_lt (lintegral_mono fun η => enorm_pairTerm_le ξ (f η) (g (ξ - η))) ?_
  rw [lintegral_const_mul' _ _ (by simp)]
  exact ENNReal.mul_lt_top (by simp) hξ

/-- For `f`, `g` in `L¹` of the measure `(1 + |ξ|)ᵏ dξ`, which is `weightedVolume k`, the integral
`∫ |f(η)| |g(ξ - η)| dη` is finite for almost every `ξ`. -/
theorem ae_conv_lt_top {k : ℕ} {f g : Space → Coef} (hf : MemLp f 1 (weightedVolume k))
    (hg : MemLp g 1 (weightedVolume k)) :
    ∀ᵐ ξ ∂(volume : Measure Space), ∫⁻ η, ‖f η‖ₑ * ‖g (ξ - η)‖ₑ < ⊤ := by
  have ha := (aesm_of_memLp hf).eNorm
  have hb := (aesm_of_memLp hg).eNorm
  refine ae_lt_top' (aemeasurable_conv ha hb).aemeasurable ?_
  rw [lintegral_conv _ _ ha hb]
  exact ENNReal.mul_ne_top (lintegral_enorm_lt_top' hf).ne (lintegral_enorm_lt_top' hg).ne

end PressureSingle.Internal

end Breakdown.SmoothFlow
