/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegPersistAuxGain
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Topology.Limits

/-!
# Higher Sobolev regularity persists along a solution on the Fourier side

A solution on the Fourier side that is continuous in `H³` stays in `Hᵐ` on the same interval when
its initial symbol is in `Hᵐ`. The main result is `Breakdown.SmoothFlow.isHsCurve_of_persist`: for
`m ≥ 3`, a curve `F` that is continuous in `H³` on `[a, b]`, satisfies the Duhamel formula, is
solenoidal at each time and has `‖F(a)‖_{Hᵐ}` finite is continuous in `Hᵐ` on `[a, b]`. The proof
iterates the gain of half a derivative of `Breakdown.SmoothFlow.fracNormSq_varConst_gain`.
`Breakdown.SmoothFlow.isHsCurve_of_flow` in `NavierStokes.Unforced.Uniqueness.RegGlueAux` uses it.

## Motivation

The local theory gives a solution that is continuous in `H³`. If the initial symbol is in `Hᵐ` for
a larger `m`, does the solution stay in `Hᵐ` on the same interval? This module says yes. The
regularity step needs it to make the physical field smooth; it serves the chain from a profile to
the breakdown on `ℝ³` (question `unforced`).

## The idea

The solution is the heat part `e^{-4π²(t-a)|ξ|²} F(a)` plus the Duhamel integral of the nonlinear
term. The heat part is as regular as `F(a)`. If the solution is bounded in `H^r` on `[a, b]`,
the Duhamel integral is bounded in `H^{r+1/2}`. Starting from `r = 3` and repeating this
`2 (m - 3)` times gives a bound in `Hᵐ`, and once more a bound of the Duhamel integral in
`H^{m+1/2}`. A family that is bounded in `H^{m+1/2}` and continuous in `H³` is continuous in
`Hᵐ`, by splitting the frequencies at a threshold. The heat part is continuous in `Hᵐ`.

## Main results

* **all** `Breakdown.SmoothFlow.isHsCurve_of_persist`: for `m ≥ 3`, a curve `F` that is
  continuous in `H³` on `[a, b]`, satisfies the Duhamel formula, is solenoidal at each time and
  has `‖F(a)‖_{Hᵐ}` finite is continuous in `Hᵐ` on `[a, b]`.

## Relations

Uses `Breakdown.SmoothFlow.fracNormSq_varConst_gain` of
`NavierStokes.Unforced.Uniqueness.RegPersistAuxGain` and
`Breakdown.SmoothFlow.tendsto_hsNormSq_of_frac`, `Breakdown.SmoothFlow.tendsto_hsNormSq_heatPart`
and `Breakdown.SmoothFlow.fracNormSq_heatPart_le` of
`NavierStokes.Unforced.Uniqueness.RegPersistAux`. Used by
`Breakdown.SmoothFlow.isHsCurve_of_flow` in `NavierStokes.Unforced.Uniqueness.RegGlueAux`.

## What stays open

Nothing: the statement is proved for all curves in the class.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem persist_bound {m : ℕ} (hm : 3 ≤ m) {F : ℝ → Space → Coef} {a b : ℝ}
    (h3 : IsHsCurve 3 F a b) (hd : IsVarConstSymbol F a b)
    (hs : ∀ t ∈ Icc a b, IsSolenoidalSymbol (F t)) (h0 : hsNormSq m (F a) < ⊤) :
    ∀ n : ℕ, n ≤ 2 * (m - 3) →
      ∃ B : ℝ, ∀ t ∈ Icc a b, fracNormSq (3 + (n : ℝ) / 2) (F t) ≤ ENNReal.ofReal B := by
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨B, hB⟩ := hsNormSq_bdd_of_curve h3
    refine ⟨B, fun t ht => ?_⟩
    have h := fracNormSq_natCast 3 (F t)
    have e : (3 + ((0 : ℕ) : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
    rw [e, h]
    exact hB t ht
  | succ n ih =>
    intro hn
    obtain ⟨B, hB⟩ := ih (by omega)
    obtain ⟨B', hB'⟩ := fracNormSq_varConst_gain h3 hd hs (r := 3 + (n : ℝ) / 2) (by positivity) hB
    have hn' : n + 1 + 6 ≤ 2 * m := by omega
    have hnr : ((n + 1 + 6 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hn'
    push_cast at hnr
    have heq : (3 + ((n + 1 : ℕ) : ℝ) / 2) = 3 + (n : ℝ) / 2 + 1 / 2 := by push_cast; ring
    have hle : 3 + (n : ℝ) / 2 + 1 / 2 ≤ (m : ℝ) := by linarith
    have hfin : 2 * hsNormSq m (F a) + 2 * ENNReal.ofReal B' ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) h0.ne,
        ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ENNReal.ofReal_ne_top⟩
    refine ⟨(2 * hsNormSq m (F a) + 2 * ENNReal.ofReal B').toReal, fun t ht => ?_⟩
    rw [ENNReal.ofReal_toReal hfin, heq]
    have hFa : AEStronglyMeasurable (F a) volume := (h3.1 a ⟨le_rfl, ht.1.trans ht.2⟩).1
    have hsplit : F t = heatPart a (F a) t + (F t - heatPart a (F a) t) := (add_sub_cancel _ _).symm
    calc fracNormSq (3 + (n : ℝ) / 2 + 1 / 2) (F t)
        = fracNormSq (3 + (n : ℝ) / 2 + 1 / 2) (heatPart a (F a) t + (F t - heatPart a (F a) t)) := by
          rw [← hsplit]
      _ ≤ 2 * fracNormSq (3 + (n : ℝ) / 2 + 1 / 2) (heatPart a (F a) t) +
          2 * fracNormSq (3 + (n : ℝ) / 2 + 1 / 2) (F t - heatPart a (F a) t) :=
            fracNormSq_add_le _ (aestronglyMeasurable_heatPart hFa _ _)
              ((h3.1 t ht).1.sub (aestronglyMeasurable_heatPart hFa _ _))
      _ ≤ 2 * hsNormSq m (F a) + 2 * ENNReal.ofReal B' := by
          gcongr
          · calc fracNormSq (3 + (n : ℝ) / 2 + 1 / 2) (heatPart a (F a) t)
                ≤ fracNormSq (3 + (n : ℝ) / 2 + 1 / 2) (F a) := fracNormSq_heatPart_le _ ht.1 _
              _ ≤ fracNormSq (m : ℝ) (F a) := fracNormSq_mono hle _
              _ = hsNormSq m (F a) := fracNormSq_natCast m _
          · exact hB' t ht

/-- A solution that is continuous in `H³` and starts in `Hᵐ` is continuous in `Hᵐ`. In full: for
`m ≥ 3`, a curve `F` that is continuous in `H³` on `[a, b]`, satisfies the Duhamel formula, is
solenoidal at each time and has `‖F(a)‖_{Hᵐ}` finite is continuous in `Hᵐ` on `[a, b]`. The proof
applies `Breakdown.SmoothFlow.fracNormSq_varConst_gain` `2 (m - 3)` times to get a bound in `Hᵐ` and
once more to bound `F(t)` minus the heat part in `H^{m+1/2}`, and a family that is bounded in
`H^{m+1/2}` and continuous in `H³` is continuous in `Hᵐ` by
`Breakdown.SmoothFlow.tendsto_hsNormSq_of_frac`. -/
theorem isHsCurve_of_persist {m : ℕ} (hm : 3 ≤ m) {F : ℝ → Space → Coef} {a b : ℝ}
    (h3 : IsHsCurve 3 F a b) (hd : IsVarConstSymbol F a b)
    (hs : ∀ t ∈ Icc a b, IsSolenoidalSymbol (F t)) (h0 : hsNormSq m (F a) < ⊤) :
    IsHsCurve m F a b := by
  rcases lt_or_ge b a with hba | hab
  · refine ⟨fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr hba), fun t ht => ?_⟩
    exact absurd (ht.1.trans ht.2) (not_le.mpr hba)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  obtain ⟨Bm, hBm⟩ := persist_bound hm h3 hd hs h0 (2 * (m - 3)) le_rfl
  have hlev : (3 + ((2 * (m - 3) : ℕ) : ℝ) / 2) = (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hm]
    push_cast
    ring
  rw [hlev] at hBm
  have hBHs : ∀ t ∈ Icc a b, hsNormSq m (F t) ≤ ENNReal.ofReal Bm := fun t ht => by
    rw [← fracNormSq_natCast]
    exact hBm t ht
  refine ⟨fun t ht => ⟨(h3.1 t ht).1, (hBHs t ht).trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  obtain ⟨B', hB'⟩ := fracNormSq_varConst_gain h3 hd hs (r := (m : ℝ)) (by positivity) hBm
  set G : ℝ → Space → Coef := fun t => F t - heatPart a (F a) t with hGdef
  have hheat : ∀ k : ℕ, hsNormSq k (F a) < ⊤ → ∀ t₀ ∈ Icc a b,
      Tendsto (fun t => hsNormSq k (heatPart a (F a) t - heatPart a (F a) t₀)) (𝓝[Icc a b] t₀) (𝓝 0) :=
    fun k hk t₀ ht₀ => tendsto_hsNormSq_heatPart (h3.1 a ha).1 hk t₀ ht₀
  have hHm : ∀ t, AEStronglyMeasurable (heatPart a (F a) t) volume :=
    fun t => aestronglyMeasurable_heatPart (h3.1 a ha).1 a t
  have hGmeas : ∀ t ∈ Icc a b, AEStronglyMeasurable (G t) volume :=
    fun t ht => (h3.1 t ht).1.sub (hHm t)
  have hG3 : ∀ t₀ ∈ Icc a b, Tendsto (fun t => hsNormSq 3 (G t - G t₀)) (𝓝[Icc a b] t₀) (𝓝 0) := by
    intro t₀ ht₀
    refine tendsto_zero_of_le_two_mul_add (h3.2 t₀ ht₀) (hheat 3 (h3.1 a ha).2 t₀ ht₀) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have e : G t - G t₀ = (F t - F t₀) - (heatPart a (F a) t - heatPart a (F a) t₀) := by
      simp only [hGdef]
      exact sub_sub_sub_comm _ _ _ _
    rw [e]
    exact persistHs_sub_le 3 ((h3.1 t ht).1.sub (h3.1 t₀ ht₀).1) ((hHm t).sub (hHm t₀))
  have hGm := tendsto_hsNormSq_of_frac (m := m) (r := (m : ℝ) + 1 / 2) (by linarith) hGmeas hB' hG3
  intro t₀ ht₀
  refine tendsto_zero_of_le_two_mul_add (hheat m h0 t₀ ht₀) (hGm t₀ ht₀) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e : F t - F t₀ = (heatPart a (F a) t - heatPart a (F a) t₀) + (G t - G t₀) := by
    simp only [hGdef]
    abel
  rw [e]
  exact persistHs_add_le m ((hHm t).sub (hHm t₀)) ((hGmeas t ht).sub (hGmeas t₀ ht₀))

end Breakdown.SmoothFlow
