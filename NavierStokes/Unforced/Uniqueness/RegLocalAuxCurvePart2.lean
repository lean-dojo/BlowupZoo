/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart3
public import NavierStokes.Unforced.Uniqueness.RegUniqueAux2
public import NavierStokes.Unforced.Uniqueness.RegPersistAux
public import PDE.Analysis.Complex.Definitions

/-!
# The nonlinear term along a continuous curve: joint measurability and a uniform bound

Along a curve `G` of symbols that is continuous in a Sobolev class, the nonlinear term `N(G(s))` is
measurable in `(ξ, s)` and bounded. `Breakdown.SmoothFlow.nonlinSymbol_aestronglyMeasurable_curve`
gives the measurability for `G` continuous in `Hᵐ`, `m ≥ 1`, and
`Breakdown.SmoothFlow.hsNormSq_nonlinSymbol_curve_le` gives `‖N(G(s))‖²_{Hᵏ} ≤ K` for `G` continuous
in `H^{k+1}`, `k ≥ 2`. `NavierStokes.Unforced.Uniqueness.RegLocalAuxCurve` and
`NavierStokes.Unforced.Frac.RegPowerMildMapCurve` use both.

## Motivation

To integrate the nonlinear term in time along a curve of symbols, one needs it to be jointly
measurable and bounded in a Sobolev norm. This module proves both. It serves the local existence
of the regularity step of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

Along a curve `G` that is continuous in `Hᵐ`, `m ≥ 1`, the advection symbol is continuous in
`(ξ, s)`, and the projection `P(ξ)` is measurable in `ξ`, so the nonlinear term is jointly
measurable. For the bound, the tame estimate gives
`‖N(f)‖²_{Hᵏ} ≤ C ‖f‖²_{H^{k+1}} ‖f‖²_{H^{k+1}}`, and the `H^{k+1}` norm is bounded on a compact
interval along a continuous curve.

## Main results

* **all** `Breakdown.SmoothFlow.nonlinSymbol_aestronglyMeasurable_curve`: for `m ≥ 1` and a
  curve `G` that is continuous in `Hᵐ` on `[a, b]`, the function `(ξ, s) ↦ N(G(s))(ξ)` is
  measurable up to a null set on `ℝ³ × [a, b]`.
* **all** `Breakdown.SmoothFlow.hsNormSq_nonlinSymbol_curve_le`: for `k ≥ 2` and a curve `G`
  that is continuous in `H^{k+1}` on `[a, b]`, there is `K` with `‖N(G(s))‖²_{Hᵏ} ≤ K` for all
  `s` in `[a, b]`.

## Relations

Uses `Breakdown.SmoothFlow.continuousOn_advectionBilin_curve` of
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart3`, and bounds of
`NavierStokes.Unforced.Uniqueness.RegUniqueAux2` and
`NavierStokes.Unforced.Uniqueness.RegPersistAux`. Used by
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurve` and by
`NavierStokes.Unforced.Frac.RegPowerMildMapCurve`.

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

/-- Along a curve that is continuous in `Hᵐ`, `m ≥ 1`, the nonlinear term is measurable in `(ξ, s)`.
That is, for `IsHsCurve m G a b` the function `(ξ, s) ↦ nonlinSymbol (G s) ξ` is measurable up to a
null set on `ℝ³ × [a, b]`. The proof composes the advection symbol, which is continuous in `(ξ, s)`
by `Breakdown.SmoothFlow.continuousOn_advectionBilin_curve`, with the projection `divFreeC`, which
is measurable in the frequency and the vector together. -/
theorem nonlinSymbol_aestronglyMeasurable_curve {m : ℕ} (hm : 1 ≤ m) {G : ℝ → Space → Coef} {a b : ℝ}
    (hG : IsHsCurve m G a b) :
    AEStronglyMeasurable (fun p : Space × ℝ => nonlinSymbol (G p.2) p.1)
      ((volume : Measure Space).prod (volume.restrict (Icc a b))) := by
  have hμ : (volume : Measure Space).prod (volume.restrict (Icc a b)) =
      ((volume : Measure Space).prod (volume : Measure ℝ)).restrict (univ ×ˢ Icc a b) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hA : AEStronglyMeasurable (fun p : Space × ℝ => advectionBilin (G p.2) (G p.2) p.1)
      ((volume : Measure Space).prod (volume.restrict (Icc a b))) := by
    rw [hμ]
    exact (continuousOn_advectionBilin_curve hm hG).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Icc)
  have hP : AEMeasurable (fun p : Space × ℝ => (p.1, advectionBilin (G p.2) (G p.2) p.1))
      ((volume : Measure Space).prod (volume.restrict (Icc a b))) :=
    measurable_fst.aemeasurable.prodMk hA.aemeasurable
  have hL := (measurable_divFreeC_pair.comp_aemeasurable hP).neg
  exact hL.aestronglyMeasurable

private theorem hsNormSq_nonlinSymbol_le_four (k : ℕ) (f : Space → Coef) :
    hsNormSq k (nonlinSymbol f) ≤ 4 * hsNormSq k (advectionBilin f f) := by
  unfold hsNormSq
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun ξ => ?_
  have h1 : ‖nonlinSymbol f ξ‖ₑ ≤ 2 * ‖advectionBilin f f ξ‖ₑ := by
    simp only [nonlinSymbol, advectionSymbol, eNorm_neg]
    rw [← ofReal_norm, ← ofReal_norm]
    calc ENNReal.ofReal ‖divFreeC ξ (advectionBilin f f ξ)‖
        ≤ ENNReal.ofReal (2 * ‖advectionBilin f f ξ‖) := ENNReal.ofReal_le_ofReal (norm_divFreeC_le ξ _)
      _ = 2 * ENNReal.ofReal ‖advectionBilin f f ξ‖ := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        norm_num
  have h2 : ‖nonlinSymbol f ξ‖ₑ ^ 2 ≤ 4 * ‖advectionBilin f f ξ‖ₑ ^ 2 := by
    calc ‖nonlinSymbol f ξ‖ₑ ^ 2 ≤ (2 * ‖advectionBilin f f ξ‖ₑ) ^ 2 := by gcongr
      _ = 4 * ‖advectionBilin f f ξ‖ₑ ^ 2 := by rw [mul_pow]; norm_num
  calc ENNReal.ofReal (hsWeight k ξ) * ‖nonlinSymbol f ξ‖ₑ ^ 2
      ≤ ENNReal.ofReal (hsWeight k ξ) * (4 * ‖advectionBilin f f ξ‖ₑ ^ 2) := by gcongr
    _ = 4 * (ENNReal.ofReal (hsWeight k ξ) * ‖advectionBilin f f ξ‖ₑ ^ 2) := by ring

/-- For `k ≥ 2` and a curve `G` that is continuous in `H^(k+1)` on `[a, b]`, the nonlinear term
`nonlinSymbol (G s)` is bounded in `Hᵏ`. That is, there is `K` with
`hsNormSq k (nonlinSymbol (G s)) ≤ K` for all `s` in `[a, b]`. -/
theorem hsNormSq_nonlinSymbol_curve_le {k : ℕ} (hk : 2 ≤ k) {G : ℝ → Space → Coef} {a b : ℝ}
    (hG : IsHsCurve (k + 1) G a b) :
    ∃ K : ℝ, ∀ s ∈ Icc a b, hsNormSq k (nonlinSymbol (G s)) ≤ ENNReal.ofReal K := by
  obtain ⟨B, hB⟩ := hsNormSq_bdd_of_curve hG
  obtain ⟨C, hC⟩ := Breakdown.SmoothFlow.hsNormSq_advection_tame_bound k
  obtain ⟨C₁, hC₁⟩ := freqL1Norm_le_hsNormSq
  obtain ⟨C₂, hC₂⟩ := weightedFreqL1_le 1
  set R : ℝ≥0∞ := ENNReal.ofReal B ^ (1 / 2 : ℝ) with hR
  set E : ℝ≥0∞ := 4 * (ENNReal.ofReal C * ((ENNReal.ofReal C₁ * R) ^ 2 * ENNReal.ofReal B +
    ENNReal.ofReal B * (ENNReal.ofReal C₂ * R) ^ 2)) with hE
  have hRt : R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hEt : E ≠ ⊤ := by
    rw [hE]
    apply ENNReal.mul_ne_top (by norm_num)
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    apply ENNReal.add_ne_top.2
    constructor
    · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRt))
        ENNReal.ofReal_ne_top
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRt))
  refine ⟨E.toReal, fun s hs => ?_⟩
  rw [ENNReal.ofReal_toReal hEt]
  have hmeas := (hG.1 s hs).1
  have hb : hsNormSq (k + 1) (G s) ≤ ENNReal.ofReal B := hB s hs
  have hW : freqL1Norm (G s) ≤ ENNReal.ofReal C₁ * R := by
    refine (hC₁ (G s)).trans ?_
    gcongr
    rw [hR]
    exact ENNReal.rpow_le_rpow ((hsNormSq_le_of_le (m := 2) (n := k + 1) (by omega) _).trans hb) (by norm_num)
  have hGW : gradFreqL1Norm (G s) ≤ ENNReal.ofReal C₂ * R := by
    refine (gradFreqL1Norm_le_weighted (G s)).trans ((hC₂ (G s)).trans ?_)
    gcongr
    rw [hR]
    exact ENNReal.rpow_le_rpow ((hsNormSq_le_of_le (m := 1 + 2) (n := k + 1) (by omega) _).trans hb) (by norm_num)
  have hk' : hsNormSq k (G s) ≤ ENNReal.ofReal B := (hsNormSq_le_of_le (by omega) _).trans hb
  refine (hsNormSq_nonlinSymbol_le_four k (G s)).trans ?_
  rw [hE]
  gcongr
  refine (hC (G s) (G s) hmeas hmeas).trans ?_
  gcongr

end Breakdown.SmoothFlow
