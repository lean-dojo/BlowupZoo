/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxSymm
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxHs
public import NavierStokes.Unforced.Uniqueness.RegCurveAuxBilin
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# Sobolev bounds of the nonlinear term and of the difference of two nonlinear terms

The nonlinear term `N` is locally Lipschitz from `Hᵐ` to `H^{m-1}` for `m ≥ 3`, which is what makes
the Picard map a contraction. `Breakdown.SmoothFlow.hsNormSq_nonlinSymbol_sub_le` is the Lipschitz
bound `‖N(f) - N(g)‖²_{H^{m-1}} ≤ C (‖f‖²_{Hᵐ} + ‖g‖²_{Hᵐ}) ‖f - g‖²_{Hᵐ}` for measurable symbols
`f`, `g` with finite `Hᵐ` norms. `Breakdown.SmoothFlow.hsNormSq_nonlinSymbol_le` is the bound
`‖N(f)‖²_{H^{m-1}} ≤ C (‖f‖²_{Hᵐ})²`, and both come from the tame estimate of the advection term.
`NavierStokes.Unforced.Uniqueness.RegLocalAuxEst` and
`NavierStokes.Unforced.Frac.RegPowerMildMapEst` use them.

## Motivation

The Picard map is a contraction if the nonlinear term is locally Lipschitz from `Hᵐ` to `H^{m-1}`.
This module proves the bound and the Lipschitz bound. It serves the local existence of the
regularity step of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The projection `P(ξ)` does not increase the norm, so the nonlinear term is bounded by the
advection term. The tame estimate of the advection term in `H^{m-1}`, with the `L¹` norms of
the symbol and of `|ξ|` times the symbol bounded by the `H³` norm, gives
`‖N(f)‖²_{H^{m-1}} ≤ C ‖f‖⁴_{Hᵐ}` for `m ≥ 3`. The advection term is bilinear, so
`A(f, f) - A(g, g) = A(f - g, f) + A(g, f - g)` almost everywhere, and the same estimate bounds
the difference.

## Main results

* **general lemma** `Breakdown.SmoothFlow.hsNormSq_nonlinSymbol_le`: for `m ≥ 3` there is `C > 0`
  such that for every symbol `f` that is measurable up to a null set,
  `‖N(f)‖²_{H^{m-1}} ≤ C (‖f‖²_{Hᵐ})²`.
* **general lemma** `Breakdown.SmoothFlow.hsNormSq_nonlinSymbol_sub_le`: for `m ≥ 3` there is
  `C > 0` such that for all such `f`, `g` with finite `Hᵐ` norms,
  `‖N(f) - N(g)‖²_{H^{m-1}} ≤ C (‖f‖²_{Hᵐ} + ‖g‖²_{Hᵐ}) ‖f - g‖²_{Hᵐ}`.

## Relations

Uses `Breakdown.SmoothFlow.hsNormSq_advection_tame_bound` of
`NavierStokes.Unforced.Uniqueness.RegToolkitAuxTame`, `Breakdown.SmoothFlow.persistHs_add_le` of
`NavierStokes.Unforced.Uniqueness.RegLocalAuxHs` and
`NavierStokes.Unforced.Uniqueness.RegCurveAuxBilin`. Used by
`NavierStokes.Unforced.Uniqueness.RegLocalAuxEst`,
`NavierStokes.Unforced.Frac.RegPowerMildMapEst` and
`NavierStokes.Unforced.FracCert.SmoothMomentStepSymbol`.

The module uses the shared lemma `Breakdown.SmoothFlow.pm_norm_projC_le` of
`NavierStokes.Unforced.Uniqueness.RegDefs`.

## What stays open

Nothing: the lemmas are proved in full generality as stated. They give the existence of the
constants, not their values.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem hsNormSq_le_of_norm_le {k : ℕ} {f g : Space → Coef} (h : ∀ ξ, ‖f ξ‖ ≤ ‖g ξ‖) :
    hsNormSq k f ≤ hsNormSq k g := by
  unfold hsNormSq
  refine lintegral_mono fun ξ => ?_
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h ξ)

private theorem hsNormSq_advectionBilin_le' (m : ℕ) (hm : 3 ≤ m) : ∃ K : ℝ, 0 < K ∧
    ∀ u v : Space → Coef, AEStronglyMeasurable u volume → AEStronglyMeasurable v volume →
      hsNormSq (m - 1) (advectionBilin u v) ≤ ENNReal.ofReal K * hsNormSq m u * hsNormSq m v := by
  obtain ⟨C0, h0⟩ := Breakdown.SmoothFlow.hsNormSq_advection_tame_bound (m - 1)
  obtain ⟨C1, h1⟩ := freqL1Norm_le_hsNormSq
  obtain ⟨C2, h2⟩ := weightedFreqL1_le 1
  refine ⟨(|C0| + 1) * ((|C1| + 1) ^ 2 + (|C2| + 1) ^ 2), by positivity, fun u v hu hv => ?_⟩
  have hW : freqL1Norm u ^ 2 ≤ ENNReal.ofReal ((|C1| + 1) ^ 2) * hsNormSq m u :=
    (sq_le_of_le_mul_rpow_half (h1 u)).trans (by gcongr; exact hsNormSq_le_of_le (by omega) u)
  have hg : gradFreqL1Norm v ≤ ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ 1) * ‖v ξ‖ₑ := by
    unfold gradFreqL1Norm
    refine lintegral_mono fun ξ => ?_
    gcongr
    simp
  have hG : gradFreqL1Norm v ^ 2 ≤ ENNReal.ofReal ((|C2| + 1) ^ 2) * hsNormSq m v :=
    (sq_le_of_le_mul_rpow_half (hg.trans (h2 v))).trans (by gcongr; exact hsNormSq_le_of_le (by omega) v)
  have hC0 : ENNReal.ofReal C0 ≤ ENNReal.ofReal (|C0| + 1) :=
    ENNReal.ofReal_le_ofReal (by linarith [le_abs_self C0])
  have hmu : hsNormSq (m - 1) u ≤ hsNormSq m u := hsNormSq_le_of_le (by omega) u
  have hidx : m - 1 + 1 = m := by omega
  calc hsNormSq (m - 1) (advectionBilin u v)
      ≤ ENNReal.ofReal C0 * (freqL1Norm u ^ 2 * hsNormSq (m - 1 + 1) v +
          hsNormSq (m - 1) u * gradFreqL1Norm v ^ 2) := h0 u v hu hv
    _ ≤ ENNReal.ofReal (|C0| + 1) * (ENNReal.ofReal ((|C1| + 1) ^ 2) * hsNormSq m u * hsNormSq m v +
          hsNormSq m u * (ENNReal.ofReal ((|C2| + 1) ^ 2) * hsNormSq m v)) := by
        rw [hidx]
        gcongr
    _ = ENNReal.ofReal ((|C0| + 1) * ((|C1| + 1) ^ 2 + (|C2| + 1) ^ 2)) * hsNormSq m u *
          hsNormSq m v := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (p := (|C1| + 1) ^ 2) (q := (|C2| + 1) ^ 2) (by positivity) (by positivity)]
        ring

private theorem norm_nonlinSymbol_le (f : Space → Coef) (ξ : Space) :
    ‖nonlinSymbol f ξ‖ ≤ ‖advectionBilin f f ξ‖ := by
  simp only [nonlinSymbol, norm_neg, advectionSymbol]
  exact pm_norm_projC_le ξ _

/-- For `m ≥ 3` there is `C > 0` such that for every symbol `f` that is measurable up to a null set,
`‖nonlinSymbol f‖²_{H^{m-1}} ≤ C (‖f‖²_{Hᵐ})²`. Here `‖f‖²_{Hᵐ}` is `hsNormSq m f`, the integral of
`(1 + |ξ|²)ᵐ |f(ξ)|²`. -/
theorem hsNormSq_nonlinSymbol_le (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ f : Space → Coef,
    AEStronglyMeasurable f volume →
      hsNormSq (m - 1) (nonlinSymbol f) ≤ ENNReal.ofReal C * hsNormSq m f ^ 2 := by
  obtain ⟨K, hK, h⟩ := hsNormSq_advectionBilin_le' m hm
  refine ⟨K, hK, fun f hf => ?_⟩
  calc hsNormSq (m - 1) (nonlinSymbol f) ≤ hsNormSq (m - 1) (advectionBilin f f) :=
        hsNormSq_le_of_norm_le (norm_nonlinSymbol_le f)
    _ ≤ ENNReal.ofReal K * hsNormSq m f * hsNormSq m f := h f f hf hf
    _ = ENNReal.ofReal K * hsNormSq m f ^ 2 := by ring

private theorem weightedVolume_zero : weightedVolume 0 = volume := by
  have : (fun ξ : Space => ENNReal.ofReal ((1 + ‖ξ‖) ^ 0)) = 1 := by
    funext ξ
    simp
  rw [weightedVolume, this, withDensity_one]

private theorem advectionBilin_sub_ae {m : ℕ} (hm : 3 ≤ m) {f g : Space → Coef}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hf' : hsNormSq m f < ⊤) (hg' : hsNormSq m g < ⊤) :
    advectionBilin f f - advectionBilin g g =ᵐ[volume]
      advectionBilin (f - g) f + advectionBilin g (f - g) := by
  obtain ⟨B, hB⟩ := exists_bilin_advection 0
  have mf : MemLp f 1 (weightedVolume (0 + 1)) :=
    memLp_weightedVolume_of_hsNormSq hf ((hsNormSq_le_of_le (by omega) f).trans_lt hf')
  have mg : MemLp g 1 (weightedVolume (0 + 1)) :=
    memLp_weightedVolume_of_hsNormSq hg ((hsNormSq_le_of_le (by omega) g).trans_lt hg')
  have md := mf.sub mg
  obtain ⟨a1, e1⟩ := hB f f mf mf
  obtain ⟨a2, e2⟩ := hB g g mg mg
  obtain ⟨a3, e3⟩ := hB (f - g) f md mf
  obtain ⟨a4, e4⟩ := hB g (f - g) mg md
  have key : (a1.sub a2).toLp (advectionBilin f f - advectionBilin g g) =
      (a3.add a4).toLp (advectionBilin (f - g) f + advectionBilin g (f - g)) := by
    rw [MemLp.toLp_sub a1 a2, MemLp.toLp_add a3 a4, ← e1, ← e2, ← e3, ← e4, MemLp.toLp_sub mf mg]
    simp only [map_sub, sub_apply]
    abel
  have := (MemLp.toLp_eq_toLp_iff _ _).mp key
  rwa [weightedVolume_zero] at this

/-- For `m ≥ 3` there is `C > 0` with `‖nonlinSymbol f - nonlinSymbol g‖²_{H^{m-1}} ≤ C (‖f‖²_{Hᵐ} +
‖g‖²_{Hᵐ}) ‖f - g‖²_{Hᵐ}`. This holds for all symbols `f`, `g` that are measurable up to null sets
and have finite `Hᵐ` norms, where `‖f‖²_{Hᵐ}` is `hsNormSq m f`. -/
theorem hsNormSq_nonlinSymbol_sub_le (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 0 < C ∧
    ∀ f g : Space → Coef, AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      hsNormSq m f < ⊤ → hsNormSq m g < ⊤ →
      hsNormSq (m - 1) (nonlinSymbol f - nonlinSymbol g) ≤
        ENNReal.ofReal C * (hsNormSq m f + hsNormSq m g) * hsNormSq m (f - g) := by
  obtain ⟨K, hK, h⟩ := hsNormSq_advectionBilin_le' m hm
  refine ⟨2 * K, by positivity, fun f g hf hg hf' hg' => ?_⟩
  have hpt : ∀ ξ, ‖(nonlinSymbol f - nonlinSymbol g) ξ‖ ≤
      ‖(advectionBilin f f - advectionBilin g g) ξ‖ := by
    intro ξ
    simp only [Pi.sub_apply, nonlinSymbol, advectionSymbol]
    rw [show -divFreeC ξ (advectionBilin f f ξ) - -divFreeC ξ (advectionBilin g g ξ) =
        -divFreeC ξ (advectionBilin f f ξ - advectionBilin g g ξ) by rw [divFreeC_sub]; abel, norm_neg]
    exact pm_norm_projC_le ξ _
  have hae := advectionBilin_sub_ae hm hf hg hf' hg'
  have hd : AEStronglyMeasurable (f - g) volume := hf.sub hg
  have hEq : hsNormSq (m - 1) (advectionBilin f f - advectionBilin g g) =
      hsNormSq (m - 1) (advectionBilin (f - g) f + advectionBilin g (f - g)) := by
    unfold hsNormSq
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ]
  obtain ⟨B, hB⟩ := exists_bilin_advection 0
  have mf : MemLp f 1 (weightedVolume (0 + 1)) :=
    memLp_weightedVolume_of_hsNormSq hf ((hsNormSq_le_of_le (by omega) f).trans_lt hf')
  have mg : MemLp g 1 (weightedVolume (0 + 1)) :=
    memLp_weightedVolume_of_hsNormSq hg ((hsNormSq_le_of_le (by omega) g).trans_lt hg')
  obtain ⟨a3, -⟩ := hB (f - g) f (mf.sub mg) mf
  obtain ⟨a4, -⟩ := hB g (f - g) mg (mf.sub mg)
  rw [weightedVolume_zero] at a3 a4
  calc hsNormSq (m - 1) (nonlinSymbol f - nonlinSymbol g)
      ≤ hsNormSq (m - 1) (advectionBilin f f - advectionBilin g g) := hsNormSq_le_of_norm_le hpt
    _ = hsNormSq (m - 1) (advectionBilin (f - g) f + advectionBilin g (f - g)) := hEq
    _ ≤ 2 * hsNormSq (m - 1) (advectionBilin (f - g) f) +
          2 * hsNormSq (m - 1) (advectionBilin g (f - g)) := persistHs_add_le _ a3.aestronglyMeasurable a4.aestronglyMeasurable
    _ ≤ 2 * (ENNReal.ofReal K * hsNormSq m (f - g) * hsNormSq m f) +
          2 * (ENNReal.ofReal K * hsNormSq m g * hsNormSq m (f - g)) := by
        gcongr
        · exact h _ _ hd hf
        · exact h _ _ hg hd
    _ = ENNReal.ofReal (2 * K) * (hsNormSq m f + hsNormSq m g) * hsNormSq m (f - g) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

end Breakdown.SmoothFlow
