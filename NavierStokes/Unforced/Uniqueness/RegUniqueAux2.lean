/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import PDE.Analysis.Complex.Definitions

/-!
# Elementary bounds for the projection, the Sobolev norms and curves of symbols

The estimates of the nonlinear term along a curve of symbols use a few elementary facts: the
projection `P(ξ)` satisfies `|P(ξ) z| ≤ 2 |z|`, the `L²` and `Ḣ¹` norms are at most the `H³` norm,
and a sum of two continuous curves is continuous. `Breakdown.SmoothFlow.hsCurve_bound` says that a
curve that is continuous in `Hᵐ` on `[a, b]` has `‖F(t)‖²_{Hᵐ} ≤ C` there for some finite `C`.
`NavierStokes.Unforced.Uniqueness.RegUniqueAux3` uses these bounds, and
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurve` uses `Breakdown.SmoothFlow.isHsCurve_add`.

## Motivation

The estimates of the nonlinear term along a curve of symbols use a few elementary facts: the
projection is bounded and linear, low norms are bounded by the `H³` norm, and the norm is bounded
along a continuous curve. This module collects them. It serves the regularity step of the chain
from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The projection `P(ξ) z = z - |ξ|⁻² (ξ · z) ξ` is linear in `z` and `|P(ξ) z| ≤ 2 |z|`. The
weights satisfy `1 ≤ (1 + |ξ|²)³` and `|ξ|² ≤ (1 + |ξ|²)³`, so `‖f‖_{L²}` and `‖f‖_{Ḣ¹}` are at
most `‖f‖_{H³}`. Both `∫ |f|` and `∫ |ξ| |f|` are at most `∫ (1 + |ξ|) |f|`. A curve that is
continuous in `Hᵐ` on a compact interval has a bounded `Hᵐ` norm, by a covering argument.

## Main results

* **general lemma** `Breakdown.SmoothFlow.hsNormSq_zero_le_three`,
  `Breakdown.SmoothFlow.homNormSq_one_le_three`: `‖f‖_{L²} ≤ ‖f‖_{H³}` and `‖f‖_{Ḣ¹} ≤ ‖f‖_{H³}`.
* **general lemma** `Breakdown.SmoothFlow.freqL1Norm_le_weighted`,
  `Breakdown.SmoothFlow.gradFreqL1Norm_le_weighted` (in
  `NavierStokes.Unforced.Uniqueness.RegDefs`): `∫ |f|` and `∫ |ξ| |f|` are at most `∫ (1 + |ξ|)
  |f|`.
* **general lemma** `Breakdown.SmoothFlow.hsNormSq_add_le_two_mul`: `‖f + g‖²_{Hᵐ} ≤ 2 (‖f‖²_{Hᵐ} +
  ‖g‖²_{Hᵐ})` when `f` is measurable up to a null set.
* **general lemma** `Breakdown.SmoothFlow.hsCurve_bound`: a curve that is continuous in `Hᵐ` on
  `[a, b]` has `‖F(t)‖²_{Hᵐ} ≤ C` on `[a, b]` for some finite `C`.
* **general lemma** `Breakdown.SmoothFlow.isHsCurve_add`, `Breakdown.SmoothFlow.nonlin_l2_bound`, in
  the last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

Uses the definitions of `NavierStokes.Unforced.Uniqueness.RegToolkit`. Used by
`NavierStokes.Unforced.Uniqueness.RegUniqueAux3`,
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart1`,
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart2`,
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxVecIntegral`,
`NavierStokes.Unforced.CertTorus.HomWiener` and `NavierStokes.Unforced.Frac.RegPowerBilinPhys`.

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

theorem divFreeC_sub (ξ : Space) (z w : Coef) : divFreeC ξ z - divFreeC ξ w = divFreeC ξ (z - w) := by
  simp only [divFreeC, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_smul]
  abel

theorem norm_divFreeC_le (ξ : Space) (z : Coef) : ‖divFreeC ξ z‖ ≤ 2 * ‖z‖ := by
  unfold divFreeC
  rw [Freq.sum_eq_inner]
  have hin := norm_inner_le_norm (𝕜 := ℂ) (freqVec ξ) z
  rw [Freq.norm_freqVec] at hin
  have key : ‖((((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * inner ℂ (freqVec ξ) z) • freqVec ξ‖ ≤ ‖z‖ := by
    rw [norm_smul, norm_mul, Freq.norm_freqVec, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
    · rw [← h0]; simp
    · calc (‖ξ‖ ^ 2)⁻¹ * ‖inner ℂ (freqVec ξ) z‖ * ‖ξ‖ ≤ (‖ξ‖ ^ 2)⁻¹ * (‖ξ‖ * ‖z‖) * ‖ξ‖ := by
            gcongr
        _ = ‖z‖ := by field_simp
  calc _ ≤ ‖z‖ + _ := norm_sub_le _ _
    _ ≤ ‖z‖ + ‖z‖ := by gcongr
    _ = 2 * ‖z‖ := by ring

theorem hsNormSq_zero_le_three (f : Space → Coef) : hsNormSq 0 f ≤ hsNormSq 3 f := by
  refine lintegral_mono fun ξ => ?_
  gcongr
  simp only [hsWeight, pow_zero]
  exact one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))

theorem homNormSq_one_le_three (f : Space → Coef) : homNormSq 1 f ≤ hsNormSq 3 f := by
  refine lintegral_mono fun ξ => ?_
  gcongr
  simp only [hsWeight, mul_one]
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num))

theorem freqL1Norm_le_weighted (f : Space → Coef) :
    freqL1Norm f ≤ ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ 1) * ‖f ξ‖ₑ := by
  refine lintegral_mono fun ξ => ?_
  refine le_mul_of_one_le_left bot_le ?_
  rw [ENNReal.one_le_ofReal, pow_one]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- `hsNormSq m (f + g) ≤ 2 * (hsNormSq m f + hsNormSq m g)` when `f` is measurable up to a null
set. Here `hsNormSq m` is the squared `Hᵐ` norm. -/
theorem hsNormSq_add_le_two_mul (m : ℕ) {f g : Space → Coef} (hf : AEStronglyMeasurable f volume) :
    hsNormSq m (f + g) ≤ 2 * (hsNormSq m f + hsNormSq m g) := by
  have hw : Measurable (fun ξ : Space => ENNReal.ofReal (hsWeight m ξ)) := by
    unfold hsWeight; fun_prop
  have hmeas : AEMeasurable (fun ξ => ENNReal.ofReal (hsWeight m ξ) * ‖f ξ‖ₑ ^ 2) volume :=
    hw.aemeasurable.mul (hf.eNorm.pow_const 2)
  unfold hsNormSq
  rw [← lintegral_add_left' hmeas, ← lintegral_const_mul' 2 _ (by simp)]
  refine lintegral_mono fun ξ => ?_
  have h1 : ‖(f + g) ξ‖ₑ ^ 2 ≤ 2 * (‖f ξ‖ₑ ^ 2 + ‖g ξ‖ₑ ^ 2) := by
    have h2 := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖f ξ‖ₑ ‖g ξ‖ₑ (p := 2) (by norm_num)
    have h3 : ‖(f + g) ξ‖ₑ ≤ ‖f ξ‖ₑ + ‖g ξ‖ₑ := eNorm_add_le _ _
    norm_num at h2
    calc ‖(f + g) ξ‖ₑ ^ 2 ≤ (‖f ξ‖ₑ + ‖g ξ‖ₑ) ^ 2 := by gcongr
      _ ≤ _ := h2
  calc ENNReal.ofReal (hsWeight m ξ) * ‖(f + g) ξ‖ₑ ^ 2
      ≤ ENNReal.ofReal (hsWeight m ξ) * (2 * (‖f ξ‖ₑ ^ 2 + ‖g ξ‖ₑ ^ 2)) := by gcongr
    _ = _ := by ring

/-- A curve `F` that is continuous in `Hᵐ` on `[a, b]` has `hsNormSq m (F t) ≤ C` for all `t` in
`[a, b]`, for some finite `C`. Here `hsNormSq m` is the squared `Hᵐ` norm. -/
theorem hsCurve_bound {m : ℕ} {F : ℝ → Space → Coef} {a b : ℝ} (hF : IsHsCurve m F a b) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc a b, hsNormSq m (F t) ≤ C := by
  have key : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc a b ∩ Icc a b, hsNormSq m (F t) ≤ C := by
    refine (isCompact_Icc (a := a) (b := b)).induction_on
      (p := fun U => ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ U ∩ Icc a b, hsNormSq m (F t) ≤ C) ?_ ?_ ?_ ?_
    · exact ⟨0, by simp, by simp⟩
    · intro s u hsu ⟨C, hC, hb⟩
      exact ⟨C, hC, fun t ht => hb t ⟨hsu ht.1, ht.2⟩⟩
    · intro s u ⟨C, hC, hb⟩ ⟨D, hD, hd⟩
      refine ⟨max C D, by simp [hC, hD], fun t ht => ?_⟩
      rcases ht.1 with h1 | h1
      · exact (hb t ⟨h1, ht.2⟩).trans (le_max_left _ _)
      · exact (hd t ⟨h1, ht.2⟩).trans (le_max_right _ _)
    · intro x hx
      have hev : ∀ᶠ t in 𝓝[Icc a b] x, hsNormSq m (F t - F x) < 1 :=
        (tendsto_order.1 (hF.2 x hx)).2 1 one_pos
      refine ⟨_, hev, 2 * (1 + hsNormSq m (F x)), ?_, fun t ht => ?_⟩
      · have := (hF.1 x hx).2
        exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨by simp, this.ne⟩)
      · have hm : AEStronglyMeasurable (F t - F x) volume :=
          (hF.1 t ht.2).1.sub (hF.1 x hx).1
        have heq : F t = (F t - F x) + F x := by abel
        rw [heq]
        refine (hsNormSq_add_le_two_mul m hm).trans ?_
        gcongr
        exact (ht.1 : hsNormSq m (F t - F x) < 1).le
  obtain ⟨C, hC, hb⟩ := key
  exact ⟨C, hC, fun t ht => hb t ⟨ht, ht⟩⟩

end Breakdown.SmoothFlow

/-! ### Lemmas shared by several modules -/

namespace Breakdown.SmoothFlow

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal FourierTransform Topology in
/-- If `IsHsCurve m F a b` and `IsHsCurve m F' a b`, then
`IsHsCurve m (fun t => F t + F' t) a b`: `Hᵐ` curves on `[a, b]` are closed under sums.
Finiteness and continuity follow from
`hsNormSq m (f + g) ≤ 2 * (hsNormSq m f + hsNormSq m g)`. -/
theorem isHsCurve_add {m : ℕ} {F F' : ℝ → Space → Coef} {a b : ℝ}
    (hF : IsHsCurve m F a b) (hF' : IsHsCurve m F' a b) :
    IsHsCurve m (fun t => F t + F' t) a b := by
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨h1', h2'⟩ := hF'
  refine ⟨fun t ht => ⟨(h1 t ht).1.add (h1' t ht).1, ?_⟩, fun t₀ ht₀ => ?_⟩
  · refine lt_of_le_of_lt (hsNormSq_add_le_two_mul m (h1 t ht).1) ?_
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨(h1 t ht).2, (h1' t ht).2⟩)
  · have hlim : Tendsto (fun t => 2 * (hsNormSq m (F t - F t₀) + hsNormSq m (F' t - F' t₀)))
        (𝓝[Icc a b] t₀) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := 2) ((h2 t₀ ht₀).add (h2' t₀ ht₀)) (Or.inr (by norm_num))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have he : F t + F' t - (F t₀ + F' t₀) = (F t - F t₀) + (F' t - F' t₀) := by abel
    rw [he]
    exact hsNormSq_add_le_two_mul m ((h1 t ht).1.sub (h1 t₀ ht₀).1)

end Breakdown.SmoothFlow

namespace Breakdown.SmoothFlow

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal FourierTransform Topology in
/-- For a curve `F` with `IsHsCurve 3 F 0 T`, there is a finite bound `B` with
`eLpNorm (nonlinSymbol (F s)) 2 volume ≤ B` for all `s` in `[0, T]`. -/
theorem nonlin_l2_bound {T : ℝ} {F : ℝ → Space → Coef}
    (hF : IsHsCurve 3 F 0 T) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ s ∈ Icc 0 T, eLpNorm (SmoothFlow.nonlinSymbol (F s)) 2 volume ≤ B := by
  obtain ⟨A, hA, hAb⟩ := hsCurve_bound hF
  obtain ⟨C₀, hC₀⟩ := hsNormSq_advection_tame_bound 0
  obtain ⟨C₁, hC₁⟩ := weightedFreqL1_le 1
  have hAt : A ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA
  set W : ℝ≥0∞ := ENNReal.ofReal C₁ * A ^ (1 / 2 : ℝ) with hW
  have hWt : W ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt
  set S : ℝ≥0∞ := ENNReal.ofReal C₀ * (W ^ 2 * A + A * W ^ 2) with hS
  have hSt : S ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top hWt) hA,
      ENNReal.mul_ne_top hA (ENNReal.pow_ne_top hWt)⟩)
  refine ⟨ENNReal.ofReal 2 * S ^ (1 / 2 : ℝ),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hSt),
    fun s hs => ?_⟩
  have hm := (hF.1 s hs).1
  have h3 : SmoothFlow.hsNormSq 3 (F s) ≤ A := hAb s hs
  have hw : SmoothFlow.freqL1Norm (F s) ≤ W :=
    (freqL1Norm_le_weighted _).trans ((hC₁ _).trans (by rw [hW]; gcongr))
  have hg : SmoothFlow.gradFreqL1Norm (F s) ≤ W :=
    (gradFreqL1Norm_le_weighted _).trans ((hC₁ _).trans (by rw [hW]; gcongr))
  have h1 : SmoothFlow.hsNormSq 1 (F s) ≤ A := (hsNormSq_le_of_le (by norm_num) _).trans h3
  have h0 : SmoothFlow.hsNormSq 0 (F s) ≤ A := (hsNormSq_zero_le_three _).trans h3
  have hadv : SmoothFlow.hsNormSq 0 (SmoothFlow.advectionSymbol (F s)) ≤ S :=
    (hC₀ (F s) (F s) hm hm).trans (by rw [hS]; gcongr)
  have hAm : AEStronglyMeasurable (SmoothFlow.advectionSymbol (F s)) volume := by
    have hc : ∀ i : Fin 3, AEStronglyMeasurable (fun η => F s η i) volume := fun i =>
      (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hm
    unfold SmoothFlow.advectionSymbol advectionBilin
    refine (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      (AEMeasurable.of_eval fun i => ?_).aestronglyMeasurable
    refine (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_).aemeasurable
    exact ((hc j).convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      ((by fun_prop : Continuous fun η : Space => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ)
        ).aestronglyMeasurable.mul (hc i))).integral_prod_right'
  have hNm : AEStronglyMeasurable (SmoothFlow.nonlinSymbol (F s)) volume := by
    have hq : Measurable Freq.freqVec := Freq.complexifyVec.continuous.measurable
    unfold SmoothFlow.nonlinSymbol divFreeC
    fun_prop
  have hle : eLpNorm (SmoothFlow.nonlinSymbol (F s)) 2 volume ≤
      ENNReal.ofReal 2 * eLpNorm (SmoothFlow.advectionSymbol (F s)) 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hNm (Eventually.of_forall fun ξ => by
      rw [SmoothFlow.nonlinSymbol, norm_neg]
      exact norm_divFreeC_le _ _) 2
  refine hle.trans ?_
  rw [eLpNorm_two_eq_hs hAm]
  gcongr

end Breakdown.SmoothFlow
