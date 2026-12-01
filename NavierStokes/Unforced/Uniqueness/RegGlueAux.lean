/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegLocal
public import NavierStokes.Unforced.Uniqueness.RegPersist
public import NavierStokes.Unforced.Uniqueness.RegConcat
public import NavierStokes.Unforced.Uniqueness.RegApriori
public import PDE.Analysis.Complex.Definitions

/-!
# Continuation of a solution on the Fourier side under a bound of the `Ḣ¹` norm

A solution on the Fourier side continues up to a given time `T` if the `Ḣ¹` norm of every solution
stays bounded. `Breakdown.SmoothFlow.exists_symbolFlow_of_homBound` says: for a measurable
solenoidal `F₀` with finite `H³` norm and `T > 0`, if every symbol flow from `F₀` up to `s ≤ T` has
`‖F(t)‖²_{Ḣ¹} ≤ M` on `[0, s]`, then there is a symbol flow from `F₀` up to `T`. A symbol flow is
`Breakdown.SmoothFlow.IsSymbolFlow`, here of order three, and
`NavierStokes.Unforced.Uniqueness.RegGlue` uses the theorem with the bound that the given mild
solution supplies.

## Motivation

Local existence gives a solution on a short interval. Does the solution exist up to a given time
`T` when the `Ḣ¹` norm of every solution stays bounded? This module proves it. It serves the
regularity step of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

A symbol flow up to time `s` is a curve of symbols that is continuous in `H³` on `[0, s]`,
satisfies the Duhamel formula, is solenoidal at each time and starts from a given symbol `F₀`.
The a priori estimate turns the bound `M` of the `Ḣ¹` norm into a bound `B` of the `H³` norm on
`[0, T]`. Local existence gives a step `δ > 0` that depends on `B` only. By induction on `k`
there is a symbol flow up to `min(kδ, T)`: the flow up to `kδ` has `H³` norm at most `B` at its
end, a local solution starts there, and the two are joined. After finitely many steps the time
`T` is reached.

## Main results

* **definition** `Breakdown.SmoothFlow.IsSymbolFlow`: `F` is continuous in `Hᵐ` on `[0, s]`,
  satisfies the Duhamel formula there, is solenoidal at each time, and `F(0) = F₀`.
* **general lemma** `Breakdown.SmoothFlow.homNormSq_one_le_hsNormSq`: `‖f‖_{Ḣ¹} ≤ ‖f‖_{H¹}`.
* **all** `Breakdown.SmoothFlow.isHsCurve_of_flow`: a symbol flow of order three whose initial
  symbol has every `Hᵐ` norm finite is continuous in `Hᵐ` on `[0, s]` for every `m`.
* **all** `Breakdown.SmoothFlow.exists_symbolFlow_of_homBound`: let `F₀` be a measurable
  solenoidal symbol with finite `H³` norm, `T > 0` and `M` real. If every symbol flow of order
  three from `F₀` up to a time `s ≤ T` has `‖F(t)‖²_{Ḣ¹} ≤ M` on `[0, s]`, then there is a symbol
  flow of order three from `F₀` up to `T`.

## Relations

Uses `Breakdown.SmoothFlow.hsNormSq_apriori`, `Breakdown.SmoothFlow.exists_local_varConst`,
`Breakdown.SmoothFlow.isHsCurve_of_persist` and the joining lemmas of
`NavierStokes.Unforced.Uniqueness.RegConcat`. Used by `Breakdown.SmoothFlow.mildRegular_of_freq`
in `NavierStokes.Unforced.Uniqueness.RegGlue` and by `NavierStokes.Unforced.Frac.RegPowerGlue`.

## What stays open

The bound of the `Ḣ¹` norm of all symbol flows is a hypothesis. In
`NavierStokes.Unforced.Uniqueness.RegGlue` it comes from the mild solution that is given.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- `F` is continuous in `Hᵐ` on `[0, s]`, satisfies the Duhamel formula there, is solenoidal at
each time, and `F(0) = F₀`. -/
def IsSymbolFlow (m : ℕ) (F : ℝ → Space → Coef) (F₀ : Space → Coef) (s : ℝ) : Prop :=
  IsHsCurve m F 0 s ∧ IsVarConstSymbol F 0 s ∧ (∀ t ∈ Icc 0 s, IsSolenoidalSymbol (F t)) ∧
    F 0 = F₀

/-- For every symbol `f`, `homNormSq 1 f ≤ hsNormSq 1 f`. The left side is the squared `Ḣ¹` norm
`∫ |ξ|² |f|² dξ` and the right side the squared `H¹` norm `∫ (1 + |ξ|²) |f|² dξ`. -/
theorem homNormSq_one_le_hsNormSq (f : Space → Coef) : homNormSq 1 f ≤ hsNormSq 1 f := by
  unfold homNormSq hsNormSq hsWeight
  refine lintegral_mono fun ξ => ?_
  gcongr
  simp only [mul_one, pow_one]
  linarith

private theorem isSymbolFlow_const {m : ℕ} {F₀ : Space → Coef}
    (hm : AEStronglyMeasurable F₀ volume) (hs : IsSolenoidalSymbol F₀) (hf : hsNormSq m F₀ < ⊤) :
    IsSymbolFlow m (fun _ => F₀) F₀ 0 := by
  refine ⟨⟨fun _ _ => ⟨hm, hf⟩, fun t₀ _ => ?_⟩, ?_, fun _ _ => hs, rfl⟩
  · have h0 : hsNormSq m (F₀ - F₀) = 0 := by simp [hsNormSq]
    simp only [h0]
    exact tendsto_const_nhds
  · intro t ht ξ
    have h : t = 0 := le_antisymm ht.2 ht.1
    subst h
    simp [heatSymbol]

/-- A symbol flow of order three whose initial symbol has every `Hᵐ` norm finite is continuous in
every `Hᵐ` on `[0, s]`. For `m ≥ 3` the proof is the persistence lemma
`Breakdown.SmoothFlow.isHsCurve_of_persist` applied to the flow, and for `m < 3` it is
`Breakdown.SmoothFlow.isHsCurve_mono`. -/
theorem isHsCurve_of_flow {F : ℝ → Space → Coef} {F₀ : Space → Coef} {s : ℝ}
    (hF : IsSymbolFlow 3 F F₀ s) (h0 : ∀ m, hsNormSq m F₀ < ⊤) (m : ℕ) :
    IsHsCurve m F 0 s := by
  rcases le_or_gt 3 m with hm | hm
  · exact isHsCurve_of_persist hm hF.1 hF.2.1 hF.2.2.1 (by rw [hF.2.2.2]; exact h0 m)
  · exact isHsCurve_mono hm.le hF.1

/-- A symbol flow continues up to the time `T` if the `Ḣ¹` norm of every symbol flow stays bounded.
For a measurable solenoidal `F₀` with finite `H³` norm and `T > 0`: if every symbol flow of order
three from `F₀` up to a time `s ≤ T` has `‖F(t)‖²_{Ḣ¹} ≤ M` on `[0, s]`, then there is one up to
`T`. The proof takes a bound `B` of the `H³` norm from `Breakdown.SmoothFlow.hsNormSq_apriori` and a
step `δ > 0` from `Breakdown.SmoothFlow.exists_local_varConst`, and builds a flow up to `min(kδ, T)`
by induction on `k`, joining a local solution at `kδ` with `isVarConstSymbol_concat`. -/
theorem exists_symbolFlow_of_homBound {F₀ : Space → Coef}
    (hm0 : AEStronglyMeasurable F₀ volume) (hs0 : IsSolenoidalSymbol F₀)
    (hf0 : hsNormSq 3 F₀ < ⊤) {T M : ℝ} (hT : 0 < T)
    (hH : ∀ s ∈ Icc 0 T, ∀ F, IsSymbolFlow 3 F F₀ s → ∀ t ∈ Icc 0 s,
      homNormSq 1 (F t) ≤ ENNReal.ofReal M) :
    ∃ F, IsSymbolFlow 3 F F₀ T := by
  obtain ⟨B, hB⟩ := hsNormSq_apriori 3 le_rfl M T (hsNormSq 3 F₀).toReal
  obtain ⟨δ, hδ, hloc⟩ := exists_local_varConst 3 le_rfl B
  have hstep : ∀ k : ℕ, ∃ F, IsSymbolFlow 3 F F₀ (min (k * δ) T) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => F₀, ?_⟩
      have h : min ((0 : ℕ) * δ) T = 0 := by simp [hT.le]
      rw [h]
      exact isSymbolFlow_const hm0 hs0 hf0
    | succ k ih =>
      obtain ⟨F, hF⟩ := ih
      rcases eq_or_lt_of_le (min_le_right ((k : ℝ) * δ) T) with hsT | hsT
      · have h1 : T ≤ (k : ℝ) * δ := min_eq_right_iff.mp hsT
        have h2 : min (((k + 1 : ℕ) : ℝ) * δ) T = T := by
          apply min_eq_right
          push_cast
          nlinarith
        rw [h2]
        rw [hsT] at hF
        exact ⟨F, hF⟩
      · have hk : (k : ℝ) * δ < T := by
          by_contra hc
          rw [min_eq_right (not_lt.mp hc)] at hsT
          exact lt_irrefl _ hsT
        rw [min_eq_left hk.le] at hF
        have hs0 : 0 ≤ (k : ℝ) * δ := by positivity
        have hsI : (k : ℝ) * δ ∈ Icc 0 T := ⟨hs0, hk.le⟩
        have hsI' : (k : ℝ) * δ ∈ Icc 0 ((k : ℝ) * δ) := ⟨hs0, le_rfl⟩
        have hbd : hsNormSq 3 (F ((k : ℝ) * δ)) ≤ ENNReal.ofReal B :=
          hB _ hsI F hF.1 hF.2.1 hF.2.2.1 (by rw [hF.2.2.2, ENNReal.ofReal_toReal hf0.ne])
            (hH _ hsI F hF) _ hsI'
        obtain ⟨G, hG0, hGc, hGd, hGs⟩ :=
          hloc _ (F ((k : ℝ) * δ)) (hF.1.1 _ hsI').1 (hF.2.2.1 _ hsI') hbd
        have hss' : min (((k + 1 : ℕ) : ℝ) * δ) T ≤ (k : ℝ) * δ + δ := by
          refine (min_le_left _ _).trans ?_
          push_cast
          linarith
        refine ⟨fun t => if t ≤ (k : ℝ) * δ then F t else G t, ?_, ?_, ?_, ?_⟩
        · exact isHsCurve_restrict le_rfl hss'
            (isHsCurve_concat hs0 (by linarith) hF.1 hGc hG0)
        · exact isVarConstSymbol_restrict hss'
            (isVarConstSymbol_concat hs0 (by linarith) hF.1 hGc hF.2.1 hGd hG0)
        · intro t ht
          by_cases h : t ≤ (k : ℝ) * δ
          · simp only [h, ite_true]
            exact hF.2.2.1 t ⟨ht.1, h⟩
          · simp only [h, ite_false]
            exact hGs t ⟨(not_le.mp h).le, ht.2.trans hss'⟩
        · simp only [hs0, ite_true]
          exact hF.2.2.2
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ)
  obtain ⟨F, hF⟩ := hstep k
  have h : min ((k : ℝ) * δ) T = T := by
    rw [min_eq_right]
    rw [div_le_iff₀ hδ] at hk
    linarith
  rw [h] at hF
  exact ⟨F, hF⟩

end Breakdown.SmoothFlow
