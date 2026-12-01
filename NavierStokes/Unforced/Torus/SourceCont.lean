/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.ShellDefs
public import NavierStokes.Unforced.Torus.Basic
public import PDE.Analysis.Complex.Definitions

/-!
# Continuity in time of the source operator on the torus

## Motivation

The operators on sequences of pieces integrate the source operator over time. For that the
map `τ ↦ sourceOp μ τ A` must be continuous for `τ > 0` (question `unforced`). The module
serves the operator norm bounds of the chain `torus`.

## The idea

For `s ≥ s₁ > 0` each Fourier coefficient of `forceV s F` is bounded by a multiple of
`√(weight k) · heatFactor s₁ k`, and these bounds are square summable. Each coefficient is
continuous in `s`. Dominated convergence in `ℓ²` gives the continuity of `s ↦ forceV s F` on
`(0, ∞)`, and `sourceOp μ τ A` is `forceV (μ τ)` of a fixed field.

## Main results

* **all** `Breakdown.Periodic.sourceOp_continuousOn`: for `μ > 0` and `A` in `L²(ℝ³)` the map
  `τ ↦ sourceOp μ τ A` is continuous on `(0, ∞)` with values in `V`.
* **all** `Breakdown.Periodic.SourceCont.Internal.forceV_continuousOn`: for every field `F`
  the map `s ↦ forceV s F` is continuous on `(0, ∞)`.
* **general lemma** `Breakdown.Periodic.SourceCont.Internal.norm_forceSeq_le_of_le`: the bound of a
  coefficient of the source term that is uniform for `s ≥ s₁`.

And one further lemma.

## Relations

The module uses `Breakdown.Periodic.sourceOp` of `NavierStokes.Unforced.Torus.ShellDefs` and
the convergence lemma `Breakdown.Periodic.Internal.tendsto_seq` of
`NavierStokes.Unforced.Torus.Basic`. `NavierStokes.Unforced.Torus.Main` passes the result to
the operator norm bounds of `NavierStokes.Unforced.Torus.OpBounds`.

## What stays open

Nothing: the continuity is proved for all `μ > 0` and all `A`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Breakdown.Periodic

namespace SourceCont.Internal

theorem forceV_apply (s : ℝ) (F : Space → Space) (k : Lattice) :
    ((forceV s F : V) : Seq) k = forceSeq s F k := rfl

/-- For `0 < s₁ ≤ s` and every field `F`, `‖forceSeq s F k‖ ≤ 2 (∫_cell ‖complexify (F x)‖ dx)
√(weight k) heatFactor s₁ k`. The right side does not depend on `s`, so this bound of a coefficient
of the source term is uniform for `s ≥ s₁`. -/
theorem norm_forceSeq_le_of_le (F : Space → Space) {s₁ s : ℝ} (h₁ : 0 < s₁) (h : s₁ ≤ s) (k : Lattice) :
    ‖forceSeq s F k‖ ≤ 2 * (∫ x in cell, ‖complexify (F x)‖) * (Real.sqrt (weight k) * heatFactor s₁ k) := by
  have hs : 0 < s := h₁.trans_le h
  have hA : ‖freqTrCoef F k‖ ≤ ∫ x in cell, ‖complexify (F x)‖ := FreqTrSeries.Internal.norm_freqTrCoef_le k
  have hw : 0 ≤ Real.sqrt (weight k) := Real.sqrt_nonneg _
  have hh : heatFactor s k ≤ heatFactor s₁ k := Internal.heatFactor_anti h k
  have hh0 : 0 ≤ heatFactor s k := Internal.heatFactor_nonneg _ _
  have hb : 0 ≤ Real.sqrt (weight k) * heatFactor s₁ k := mul_nonneg hw (Internal.heatFactor_nonneg _ _)
  calc ‖forceSeq s F k‖ ≤ Real.sqrt (weight k) * heatFactor s k * (2 * ‖freqTrCoef F k‖) :=
        Force.Internal.norm_forceSeq_le hs F k
    _ ≤ Real.sqrt (weight k) * heatFactor s₁ k * (2 * ∫ x in cell, ‖complexify (F x)‖) := by
        gcongr
    _ = 2 * (∫ x in cell, ‖complexify (F x)‖) * (Real.sqrt (weight k) * heatFactor s₁ k) := by ring

/-- For every field `F` the map `s ↦ forceV s F` is continuous on `(0, ∞)`. -/
theorem forceV_continuousOn (F : Space → Space) : ContinuousOn (fun s => forceV s F) (Ioi 0) := by
  intro s₀ hs₀
  have hs₀' : (0 : ℝ) < s₀ := hs₀
  rw [ContinuousWithinAt, tendsto_subtype_rng]
  have hev : ∀ᶠ s in 𝓝[Ioi 0] s₀, s₀ / 2 ≤ s :=
    nhdsWithin_le_nhds (Ici_mem_nhds (half_lt_self hs₀'))
  apply Internal.tendsto_seq
    (b := fun k => 2 * (∫ x in cell, ‖complexify (F x)‖) * (Real.sqrt (weight k) * heatFactor (s₀ / 2) k))
  · refine ((Breakdown.Periodic.Internal.summable_weight_heat (half_pos hs₀')).mul_left
      ((2 * ∫ x in cell, ‖complexify (F x)‖) ^ 2)).congr fun k => ?_
    simp only [mul_pow, Real.sq_sqrt (Breakdown.Periodic.Internal.weight_pos k).le]
  · intro k
    simp only [forceV_apply]
    have e : forceSeq s₀ F k = (Real.sqrt (weight k) * heatFactor s₀ k) • divFree k (freqTrCoef F k) := by
      simp only [forceSeq, ite_eq_left hs₀']
    rw [e]
    have hc : Tendsto (fun s => (Real.sqrt (weight k) * heatFactor s k) • divFree k (freqTrCoef F k))
        (𝓝[Ioi 0] s₀) (𝓝 ((Real.sqrt (weight k) * heatFactor s₀ k) • divFree k (freqTrCoef F k))) :=
      (((continuous_const.mul (Internal.continuous_heatFactor k)).smul continuous_const).tendsto
        s₀).mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    simp only [forceSeq, ite_eq_left hs']
  · filter_upwards [hev] with s hs k
    rw [forceV_apply]
    exact norm_forceSeq_le_of_le F (half_pos hs₀') hs k

end SourceCont.Internal

/-- For `μ > 0` and `A` in `L²(ℝ³)` the map `τ ↦ sourceOp μ τ A` is continuous on `(0, ∞)` with
values in `V`. -/
theorem sourceOp_continuousOn (μ : ℝ) (A : Freq.L2R) (hμ : 0 < μ) :
    ContinuousOn (fun τ => sourceOp μ τ A) (Ioi 0) := by
  have e : (fun τ => sourceOp μ τ A) =
      (fun s => forceV s (fun x => (A : Space → Space) (simCoord μ x))) ∘ (fun τ => μ * τ) := by
    funext τ
    change sourceFun μ τ A = _
    simp only [sourceFun, ite_eq_left hμ, Function.comp_apply]
  rw [e]
  refine (SourceCont.Internal.forceV_continuousOn _).comp (continuous_const.mul continuous_id).continuousOn ?_
  intro τ hτ
  exact mul_pos hμ hτ

end Breakdown.Periodic
