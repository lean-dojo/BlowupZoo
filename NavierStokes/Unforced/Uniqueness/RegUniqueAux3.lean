/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegUniqueAux2
public import NavierStokes.Unforced.Uniqueness.RegUniqueAux4
public import PDE.Analysis.Complex.Definitions

/-!
# The difference of two nonlinear terms at one frequency, and continuity in time

## Motivation

How does the nonlinear term at a fixed frequency change when the symbol changes? This module
bounds the difference of two nonlinear terms and deduces that the nonlinear term is continuous in
time along a curve that is continuous in `H³`. It serves the regularity step of the chain from a
profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The advection term is bilinear, so `A(f, f) - A(g, g) = A(f - g, f) + A(g, f - g)` wherever the
integrals converge, which is the case at every frequency for symbols in `H³`. Each term is at
most `18π` times the convolution integral `M`, and the projection costs a factor two. Since
`M(f, g)(ξ) ≤ ‖f‖_{L²} ‖g‖_{Ḣ¹}`, the difference tends to zero when `f` tends to `g` in `H³`.

## Main results

* **general lemma** `Breakdown.SmoothFlow.enorm_nonlinSymbol_sub_le`: for symbols `f`, `g` that are
  measurable up to null sets and have finite `H³` norms, and every `ξ`,
  `|N(f)(ξ) - N(g)(ξ)| ≤ 36π (M(f - g, f)(ξ) + M(g, f - g)(ξ))`.
* **all** `Breakdown.SmoothFlow.continuousOn_nonlinSymbol`: for a curve `F` that is continuous in
  `H³` on `[a, b]` and every `ξ`, the function `s ↦ N(F(s))(ξ)` is continuous on `[a, b]`.
* **general lemma** `Breakdown.SmoothFlow.convMass_lt_top`: for such `f`, `g`, `M(f, g)(ξ)` is
  finite at every `ξ`.
* **general lemma** `Breakdown.SmoothFlow.enorm_divFreeC_le`: `|P(ξ) z| ≤ 2 |z|`.
* **general lemma** `Breakdown.SmoothFlow.nonlinSymbol_bound`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

Uses `Breakdown.SmoothFlow.enorm_advectionBilin_le` and `Breakdown.SmoothFlow.convMass_le_hs` of
`NavierStokes.Unforced.Uniqueness.RegUniqueAux1`, the lemmas of
`NavierStokes.Unforced.Uniqueness.RegUniqueAux2` and
`Breakdown.SmoothFlow.advectionBilin_sub_left`, `Breakdown.SmoothFlow.advectionBilin_sub_right`
of `NavierStokes.Unforced.Uniqueness.RegUniqueAux4`. The continuity statement is used by
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxVecIntegral`,
`NavierStokes.Unforced.Frac.RegPowerBilinPhys` and `NavierStokes.Unforced.Frac.RegPowerConcat`.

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

/-- `‖divFreeC ξ z‖ ≤ 2 ‖z‖` for every `ξ` and every `z`, where `divFreeC ξ` removes the component
of `z` along `ξ`. -/
theorem enorm_divFreeC_le (ξ : Space) (z : Coef) : ‖divFreeC ξ z‖ₑ ≤ 2 * ‖z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  calc ENNReal.ofReal ‖divFreeC ξ z‖ ≤ ENNReal.ofReal (2 * ‖z‖) :=
        ENNReal.ofReal_le_ofReal (norm_divFreeC_le ξ z)
    _ = 2 * ENNReal.ofReal ‖z‖ := by rw [ENNReal.ofReal_mul (by norm_num)]; simp

/-- For symbols `f`, `g` that are measurable up to null sets and have finite `H³` norms,
`convMass f g ξ` is finite at every `ξ`. Here `convMass f g ξ = ∫ |f(η)| |ξ - η| |g(ξ - η)| dη`. -/
theorem convMass_lt_top {f g : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (hf3 : hsNormSq 3 f < ⊤) (hg3 : hsNormSq 3 g < ⊤)
    (ξ : Space) : convMass f g ξ < ⊤ := by
  refine lt_of_le_of_lt (convMass_le_hs hf hg ξ) ?_
  refine ENNReal.mul_lt_top ?_ ?_
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (lt_of_le_of_lt (hsNormSq_zero_le_three f) hf3).ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (lt_of_le_of_lt (homNormSq_one_le_three g) hg3).ne

/-- The difference of the nonlinear terms of two symbols `f`, `g` at a frequency `ξ` is bounded by
two convolution integrals. For `f`, `g` that are measurable up to null sets and have finite `H³`
norms, `|nonlinSymbol f ξ - nonlinSymbol g ξ| ≤ 36π (convMass (f - g) f ξ + convMass g (f - g) ξ)`
for every `ξ`. -/
theorem enorm_nonlinSymbol_sub_le {f g : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (hf3 : hsNormSq 3 f < ⊤) (hg3 : hsNormSq 3 g < ⊤)
    (ξ : Space) :
    ‖nonlinSymbol f ξ - nonlinSymbol g ξ‖ₑ ≤
      ENNReal.ofReal (36 * π) * (convMass (f - g) f ξ + convMass g (f - g) ξ) := by
  have e1 : advectionBilin (f - g) f ξ = advectionBilin f f ξ - advectionBilin g f ξ :=
    advectionBilin_sub_left hf hg hf ξ (convMass_lt_top hf hf hf3 hf3 ξ)
      (convMass_lt_top hg hf hg3 hf3 ξ)
  have e2 : advectionBilin g (f - g) ξ = advectionBilin g f ξ - advectionBilin g g ξ :=
    advectionBilin_sub_right hg hf hg ξ (convMass_lt_top hg hf hg3 hf3 ξ)
      (convMass_lt_top hg hg hg3 hg3 ξ)
  have key : nonlinSymbol f ξ - nonlinSymbol g ξ =
      -divFreeC ξ (advectionBilin (f - g) f ξ + advectionBilin g (f - g) ξ) := by
    rw [e1, e2, show advectionBilin f f ξ - advectionBilin g f ξ +
      (advectionBilin g f ξ - advectionBilin g g ξ) = advectionBilin f f ξ - advectionBilin g g ξ by
        abel, ← divFreeC_sub]
    simp only [nonlinSymbol, advectionSymbol]
    abel
  rw [key, eNorm_neg]
  calc ‖divFreeC ξ (advectionBilin (f - g) f ξ + advectionBilin g (f - g) ξ)‖ₑ
      ≤ 2 * ‖advectionBilin (f - g) f ξ + advectionBilin g (f - g) ξ‖ₑ := enorm_divFreeC_le _ _
    _ ≤ 2 * (‖advectionBilin (f - g) f ξ‖ₑ + ‖advectionBilin g (f - g) ξ‖ₑ) := by
        gcongr; exact eNorm_add_le _ _
    _ ≤ 2 * (ENNReal.ofReal (18 * π) * convMass (f - g) f ξ +
          ENNReal.ofReal (18 * π) * convMass g (f - g) ξ) := by
        gcongr <;> exact enorm_advectionBilin_le _ _ _
    _ = ENNReal.ofReal (36 * π) * (convMass (f - g) f ξ + convMass g (f - g) ξ) := by
        rw [← mul_add, ← mul_assoc]
        congr 1
        rw [show (36 * π) = 2 * (18 * π) by ring, ENNReal.ofReal_mul (by norm_num)]
        simp

/-- For a curve `F` that is continuous in `H³` on `[a, b]` and every `ξ`, the function
`s ↦ nonlinSymbol (F s) ξ` is continuous on `[a, b]`. -/
theorem continuousOn_nonlinSymbol {F : ℝ → Space → Coef} {a b : ℝ} (hF : IsHsCurve 3 F a b)
    (ξ : Space) : ContinuousOn (fun s => nonlinSymbol (F s) ξ) (Icc a b) := by
  obtain ⟨C, hC, hCb⟩ := hsCurve_bound hF
  intro s₀ hs₀
  have hm : ∀ t ∈ Icc a b, AEStronglyMeasurable (F t) volume := fun t ht => (hF.1 t ht).1
  have hfin : ∀ t ∈ Icc a b, hsNormSq 3 (F t) < ⊤ := fun t ht => (hF.1 t ht).2
  rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
  have hlim : Tendsto (fun t => ENNReal.ofReal (36 * π) *
      (hsNormSq 3 (F t - F s₀) ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) +
        C ^ (1 / 2 : ℝ) * hsNormSq 3 (F t - F s₀) ^ (1 / 2 : ℝ))) (𝓝[Icc a b] s₀) (𝓝 0) := by
    have h0 : Tendsto (fun t => hsNormSq 3 (F t - F s₀) ^ (1 / 2 : ℝ)) (𝓝[Icc a b] s₀) (𝓝 0) := by
      have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
      exact this.comp (hF.2 s₀ hs₀)
    have hCt : C ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
    have h1 := ENNReal.Tendsto.mul_const h0 (Or.inr hCt)
    have h2 := ENNReal.Tendsto.const_mul h0 (Or.inr hCt)
    rw [zero_mul] at h1
    rw [mul_zero] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (36 * π)) (h1.add h2)
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [eDist_eq_eNorm_sub]
  refine (enorm_nonlinSymbol_sub_le (hm t ht) (hm s₀ hs₀) (hfin t ht) (hfin s₀ hs₀) ξ).trans ?_
  gcongr
  · refine (convMass_le_hs ((hm t ht).sub (hm s₀ hs₀)) (hm t ht) ξ).trans ?_
    gcongr
    · exact hsNormSq_zero_le_three _
    · exact (homNormSq_one_le_three _).trans (hCb t ht)
  · refine (convMass_le_hs (hm s₀ hs₀) ((hm t ht).sub (hm s₀ hs₀)) ξ).trans ?_
    gcongr
    · exact (hsNormSq_zero_le_three _).trans (hCb s₀ hs₀)
    · exact homNormSq_one_le_three _

end Breakdown.SmoothFlow

/-! ### Lemmas shared by several modules -/

namespace Breakdown.SmoothFlow

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal FourierTransform Topology in
/-- If `IsHsCurve 3 F 0 T`, there is `M ≥ 0` with `‖nonlinSymbol (F s) ξ‖ ≤ M` for every `s` in
`[0, T]` and every `ξ` in `ℝ³`. The `H³` norm is bounded on `[0, T]`, and the advection term
at `ξ` is at most `18 * π` times `convMass (F s) (F s) ξ`, which Cauchy-Schwarz bounds by
that norm. -/
theorem nonlinSymbol_bound {T : ℝ} {F : ℝ → Space → Coef} (hF : IsHsCurve 3 F 0 T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, ∀ ξ, ‖SmoothFlow.nonlinSymbol (F s) ξ‖ ≤ M := by
  obtain ⟨C, hC, hCb⟩ := hsCurve_bound hF
  have hCt : C ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
  set K : ℝ≥0∞ := 2 * (ENNReal.ofReal (18 * π) * (C ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ))) with hK
  have hKt : K ≠ ⊤ := by
    rw [hK]
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hCt hCt))
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun s hs ξ => ?_⟩
  have hm := (hF.1 s hs).1
  have e : ‖SmoothFlow.nonlinSymbol (F s) ξ‖ₑ ≤ K := by
    calc ‖SmoothFlow.nonlinSymbol (F s) ξ‖ₑ = ‖divFreeC ξ (advectionSymbol (F s) ξ)‖ₑ := by
          rw [SmoothFlow.nonlinSymbol, eNorm_neg]
      _ ≤ 2 * ‖advectionSymbol (F s) ξ‖ₑ := enorm_divFreeC_le _ _
      _ ≤ 2 * (ENNReal.ofReal (18 * π) * convMass (F s) (F s) ξ) := by
          gcongr
          exact enorm_advectionBilin_le _ _ _
      _ ≤ K := by
          rw [hK]
          gcongr
          refine (convMass_le_hs hm hm ξ).trans ?_
          gcongr
          · exact (hsNormSq_zero_le_three _).trans (hCb s hs)
          · exact (homNormSq_one_le_three _).trans (hCb s hs)
  have h2 := (ENNReal.toReal_le_toReal eNorm_ne_top hKt).2 e
  simpa using h2

end Breakdown.SmoothFlow
