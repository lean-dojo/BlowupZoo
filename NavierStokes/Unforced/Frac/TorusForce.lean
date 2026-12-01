/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusForce
public import NavierStokes.Unforced.Torus.StatementsForce
public import PDE.Analysis.Complex.Definitions

/-!
# The fractional heat flow of a force exists in the space of the torus

## Motivation

The defect of the approximate solution is measured through the heat flow of its residual,
the element `fracTorusForce α τ F` of `V`. It is defined by choice: some element with the
right Fourier coefficients if one exists, and zero otherwise. Does such an element exist,
and how does it depend on `τ`? This module proves the laws, the proposition
`FracTorusForceAlgebra`. It serves the analogue with fractional dissipation of the residual
estimate of the torus chain (question `unforced`).

## The idea

The coefficient at `k` should be `exp(-(2π|k|)^(2α) τ) P_k F̂(k)` for `τ > 0`. For `α ≥ 1`
and `k ≠ 0` the fractional factor is at most the classical heat factor
`exp(-4π² |k|² τ)`, because `|k| ≥ 1`. The Fourier coefficients of `F` are bounded by the
integral of `|F|` over the cell, and the classical factor times the weight of `V` is square
summable. So the sequence is in `ℓ²` and in the subspace `V`, and the element exists. The
factors multiply, `E(s + t) = E(s) E(t)`, which gives the law
`fracTorusForce α τ F = fracTorusHeat α (τ - σ) (fracTorusForce α σ F)` for `0 < σ ≤ τ`.
Continuity in `τ` on `(0, ∞)` follows from the same summable bound.

## Main results

* **all** `Breakdown.Periodic.fracTorusForceAlgebra`: for `α ≥ 1`, if `FracTorusHeatAlgebra α`
  holds, then `FracTorusForceAlgebra α` holds: the coefficient formula of
  `fracTorusForce α τ F`, the law above, and continuity of `τ ↦ fracTorusForce α τ F` on
  `(0, ∞)`, for every field `F`.
* **definition** `Breakdown.Periodic.FracForce.Internal.vec`: for `α ≥ 1`, the element of
  `V` with the sequence `Breakdown.Periodic.FracForce.Internal.seq`, whose entry at `k` is
  `√(weight k) exp(-(2π|k|)^(2α) τ) P_k F̂(k)` for `τ > 0` and zero otherwise.
* **all** `Breakdown.Periodic.FracForce.Internal.vec_spec`,
  `Breakdown.Periodic.FracForce.Internal.force_eq`: this element has the specified
  coefficients, and `fracTorusForce α τ F` equals it.
* **all** `Breakdown.Periodic.FracForce.Internal.vec_continuousOn`: `s ↦ vec s F` is
  continuous on `(0, ∞)`.
* and 11 further lemmas on the factor and on the summability of the sequence, and one
  further theorem.

## Relations

The definitions and the statement are in `NavierStokes.Unforced.Frac.StTorusForce`; the
classical heat factor and the weight are those of the folder `Torus`
(`NavierStokes.Unforced.Torus.StatementsForce`). `NavierStokes.Unforced.Frac.TorusBlowupExports`
and `NavierStokes.Unforced.Frac.TorusCompareWindow` use
`Breakdown.Periodic.fracTorusForceAlgebra`; the smoothing bound and the source operator are
built on it.

The module uses the shared lemma `Breakdown.Periodic.factor_le_heat` of
`NavierStokes.Unforced.Frac.StTorusBasic`.

The module uses the shared lemmas `Breakdown.Periodic.fracLatticeFactor_add` of
`NavierStokes.Unforced.Frac.StTorusBasic`.

## What stays open

Nothing inside the module: the laws hold for every `α ≥ 1` and every field `F`, given the
laws of the heat flow.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Breakdown.Periodic

namespace FracForce.Internal

theorem factor_anti (α : ℝ) {s t : ℝ} (h : s ≤ t) (k : Lattice) :
    fracLatticeFactor α t k ≤ fracLatticeFactor α s k := by
  unfold fracLatticeFactor
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact mul_le_mul_of_nonneg_left (max_le_max h le_rfl) (Real.rpow_nonneg (by positivity) _)

def seq (α τ : ℝ) (F : Space → Space) (k : Lattice) : Coef :=
  if 0 < τ then (Real.sqrt (weight k) * fracLatticeFactor α τ k) • divFree k (freqTrCoef F k) else 0

theorem norm_seq_le_of_le {α : ℝ} (hα : 1 ≤ α) (F : Space → Space) {s₁ s : ℝ} (h₁ : 0 < s₁)
    (h : s₁ ≤ s) (k : Lattice) :
    ‖seq α s F k‖ ≤ 2 * (∫ x in cell, ‖complexify (F x)‖) * (Real.sqrt (weight k) * heatFactor s₁ k) := by
  have hs : 0 < s := h₁.trans_le h
  have hA : ‖freqTrCoef F k‖ ≤ ∫ x in cell, ‖complexify (F x)‖ := FreqTrSeries.Internal.norm_freqTrCoef_le k
  have hw : 0 ≤ Real.sqrt (weight k) := Real.sqrt_nonneg _
  have hh : fracLatticeFactor α s k ≤ heatFactor s₁ k :=
    (factor_anti α h k).trans (factor_le_heat hα s₁ k)
  have hh0 : 0 ≤ fracLatticeFactor α s k := factor_nonneg _ _ _
  have hb : 0 ≤ Real.sqrt (weight k) * heatFactor s₁ k := mul_nonneg hw (Internal.heatFactor_nonneg _ _)
  unfold seq
  rw [ite_eq_left hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw hh0)]
  calc Real.sqrt (weight k) * fracLatticeFactor α s k * ‖divFree k (freqTrCoef F k)‖
      ≤ Real.sqrt (weight k) * fracLatticeFactor α s k * (2 * ‖freqTrCoef F k‖) :=
        mul_le_mul_of_nonneg_left (Breakdown.Periodic.Internal.norm_divFree_le _ _) (mul_nonneg hw hh0)
    _ ≤ Real.sqrt (weight k) * heatFactor s₁ k * (2 * ∫ x in cell, ‖complexify (F x)‖) := by
        gcongr
    _ = 2 * (∫ x in cell, ‖complexify (F x)‖) * (Real.sqrt (weight k) * heatFactor s₁ k) := by ring

theorem summable_bound (A : ℝ) {s : ℝ} (hs : 0 < s) :
    Summable fun k => (2 * A * (Real.sqrt (weight k) * heatFactor s k)) ^ 2 := by
  refine ((Breakdown.Periodic.Internal.summable_weight_heat hs).mul_left ((2 * A) ^ 2)).congr fun k => ?_
  simp only [mul_pow, Real.sq_sqrt (Breakdown.Periodic.Internal.weight_pos k).le]

theorem memℓp_seq {α : ℝ} (hα : 1 ≤ α) (τ : ℝ) (F : Space → Space) : Memℓp (seq α τ F) 2 := by
  by_cases hτ : 0 < τ
  · rw [memℓp_gen_iff (by norm_num)]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_bound (∫ x in cell, ‖complexify (F x)‖) hτ)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_seq_le_of_le hα F hτ le_rfl k) 2
  · have h : seq α τ F = 0 := funext fun k => ite_eq_right hτ
    rw [h]
    exact zero_memℓp

theorem seq_mem {α : ℝ} (hα : 1 ≤ α) (τ : ℝ) (F : Space → Space) :
    (⟨seq α τ F, memℓp_seq hα τ F⟩ : Seq) ∈ fieldSpace := by
  change (∀ k i, (seq α τ F (-k)).ofLp i = starRingEnd ℂ ((seq α τ F k).ofLp i)) ∧
    ∀ k, divPairing k (seq α τ F k) = 0
  refine ⟨fun k i => ?_, fun k => ?_⟩
  · unfold seq
    split_ifs with hτ
    · rw [Breakdown.Periodic.weight_neg, factor_neg, PiLp.smul_apply, PiLp.smul_apply,
        Force.Internal.divFree_neg_apply k (Force.Internal.freqTrCoef_neg_apply F k)]
      simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    · simp
  · unfold seq
    split_ifs with hτ
    · rw [Breakdown.Periodic.divPairing_smul, Breakdown.Periodic.Internal.divPairing_divFree, mul_zero]
    · simp [divPairing]

def vec {α : ℝ} (hα : 1 ≤ α) (τ : ℝ) (F : Space → Space) : V :=
  ⟨⟨seq α τ F, memℓp_seq hα τ F⟩, seq_mem hα τ F⟩

theorem vec_apply {α : ℝ} (hα : 1 ≤ α) (τ : ℝ) (F : Space → Space) (k : Lattice) :
    ((vec hα τ F : V) : Seq) k = seq α τ F k := rfl

theorem vec_spec {α : ℝ} (hα : 1 ≤ α) (τ : ℝ) (F : Space → Space) :
    FracTorusForceSpec α τ F (vec hα τ F) := by
  intro k
  show (Real.sqrt (weight k))⁻¹ • seq α τ F k = _
  unfold seq fracTorusForceCoef
  split_ifs with hτ
  · rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (Internal.sqrt_weight_pos k).ne', one_mul]
  · simp

theorem force_eq {α : ℝ} (hα : 1 ≤ α) (τ : ℝ) (F : Space → Space) :
    fracTorusForce α τ F = vec hα τ F := by
  have h : ∃ w, FracTorusForceSpec α τ F w := ⟨vec hα τ F, vec_spec hα τ F⟩
  unfold fracTorusForce
  rw [dite_eq_left h]
  exact coeff_injective fun k => by rw [h.choose_spec k, vec_spec hα τ F k]

theorem vec_continuousOn {α : ℝ} (hα : 1 ≤ α) (F : Space → Space) :
    ContinuousOn (fun s => vec hα s F) (Ioi 0) := by
  intro s₀ hs₀
  have hs₀' : (0 : ℝ) < s₀ := hs₀
  rw [ContinuousWithinAt, tendsto_subtype_rng]
  have hev : ∀ᶠ s in 𝓝[Ioi 0] s₀, s₀ / 2 ≤ s :=
    nhdsWithin_le_nhds (Ici_mem_nhds (half_lt_self hs₀'))
  apply Internal.tendsto_seq
    (b := fun k => 2 * (∫ x in cell, ‖complexify (F x)‖) * (Real.sqrt (weight k) * heatFactor (s₀ / 2) k))
    (summable_bound _ (half_pos hs₀'))
  · intro k
    simp only [vec_apply]
    have e : seq α s₀ F k = (Real.sqrt (weight k) * fracLatticeFactor α s₀ k) • divFree k (freqTrCoef F k) := by
      simp only [seq, ite_eq_left hs₀']
    rw [e]
    have hc : Tendsto (fun s => (Real.sqrt (weight k) * fracLatticeFactor α s k) • divFree k (freqTrCoef F k))
        (𝓝[Ioi 0] s₀) (𝓝 ((Real.sqrt (weight k) * fracLatticeFactor α s₀ k) • divFree k (freqTrCoef F k))) :=
      (((continuous_const.mul (continuous_factor α k)).smul continuous_const).tendsto
        s₀).mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    simp only [seq, ite_eq_left hs']
  · filter_upwards [hev] with s hs k
    rw [vec_apply]
    exact norm_seq_le_of_le hα F (half_pos hs₀') hs k

end FracForce.Internal

open FracForce.Internal

theorem fracTorusForceAlgebra (α : ℝ) (hα : 1 ≤ α) (hH : FracTorusHeatAlgebra α) :
    FracTorusForceAlgebra α := by
  refine ⟨fun τ F k => ?_, fun σ τ hσ hστ F => ?_, fun F => ?_⟩
  · rw [force_eq hα]
    exact vec_spec hα τ F k
  · apply coeff_injective
    intro k
    rw [hH.1, force_eq hα, force_eq hα, vec_spec hα, vec_spec hα]
    unfold fracTorusForceCoef
    rw [ite_eq_left (hσ.trans_le hστ), ite_eq_left hσ, smul_smul]
    congr 1
    have e := fracLatticeFactor_add α (sub_nonneg.2 hστ) hσ.le k
    rw [sub_add_cancel] at e
    rw [e]
  · have e : (fun τ => fracTorusForce α τ F) = fun τ => vec hα τ F := funext fun τ => force_eq hα τ F
    rw [e]
    exact vec_continuousOn hα F

end Breakdown.Periodic
