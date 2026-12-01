/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Uniqueness.RegConcat
public import PDE.Analysis.Complex.Definitions

/-!
# Existence of the solution on the Fourier side up to a given time

## Motivation

A mild solution in `Freq.X` from a test field is identified with a solution on the Fourier
side in Sobolev classes. That solution must exist on the whole time interval of the mild
solution. This module proves existence up to a time `T` under a bound of the homogeneous norm
of order one, and that the solution stays in every Sobolev class. It serves the regularity
of mild solutions on `ℝ³`, in the analogue with fractional dissipation (question `unforced`).

## The idea

`IsPowerSymbolFlow α m F F₀ s` collects: `F` is a continuous curve in the Sobolev class of
order `m` on `[0, s]`, satisfies the Duhamel formula, is solenoidal, and starts at `F₀`. The
constant curve is a flow on `[0, 0]`. Local existence gives a time step that depends only on
a bound of the Sobolev norm of order three. Under the hypothesis that every flow on a
subinterval has its `Ḣ¹` norm squared bounded by `M`, the a priori statement bounds the
Sobolev norm by one constant, so the time step is uniform, and finitely many steps joined by
the concatenation statement reach `T`. Regularity in every Sobolev class is the persistence
statement.

## Main results

* **all** `Breakdown.SmoothFlow.powerFlow_of`: for `α > 1`, `PowerLocalStatement α`,
  `PowerConcatStatement α`, `PowerPersistStatement α` and `PowerAprioriStatement α` imply
  `PowerFlowStatement α`: a flow of order three whose datum has all Sobolev norms finite is a
  curve in every Sobolev class; and for a measurable solenoidal `F₀` with finite Sobolev norm
  of order three, `T > 0` and `M`, if every flow of order three from `F₀` on `[0, s]`,
  `s ≤ T`, has `homNormSq 1 (F t) ≤ M`, then a flow of order three from `F₀` on `[0, T]`
  exists.
* **all** `Breakdown.SmoothFlow.PowerInternal.flow_exists`: the existence part, from the
  local, concatenation and a priori statements.
* **all** `Breakdown.SmoothFlow.PowerInternal.flow_regular`: the regularity part, from the
  persistence statement.
* **all** `Breakdown.SmoothFlow.PowerInternal.flow_const`: the constant curve at a measurable
  solenoidal symbol with finite Sobolev norm of order `m` is a flow on `[0, 0]`.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpaceReg`; the module uses
`NavierStokes.Unforced.Uniqueness.RegConcat`. The end theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports` (`Breakdown.FracInternal.SpaceAssembly.flow`), as a
hypothesis of `Breakdown.fracMildRegular_of`.

## What stays open

The four propositions are hypotheses here; the export module supplies them. The bound of the
`Ḣ¹` norm along all flows is a hypothesis of the existence statement.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow.PowerInternal

open Breakdown.Freq
open Breakdown.SmoothFlow

theorem flow_const {α : ℝ} {m : ℕ} {F₀ : Space → Coef}
    (hm : AEStronglyMeasurable F₀ volume) (hs : IsSolenoidalSymbol F₀) (hf : hsNormSq m F₀ < ⊤) :
    IsPowerSymbolFlow α m (fun _ => F₀) F₀ 0 := by
  refine ⟨⟨fun _ _ => ⟨hm, hf⟩, fun t₀ _ => ?_⟩, ?_, fun _ _ => hs, rfl⟩
  · have h0 : hsNormSq m (F₀ - F₀) = 0 := by simp [hsNormSq]
    simp only [h0]
    exact tendsto_const_nhds
  · intro t ht ξ
    have h : t = 0 := le_antisymm ht.2 ht.1
    subst h
    simp [powerHeatSymbol]

theorem flow_regular {α : ℝ} (h3 : PowerPersistStatement α) {F : ℝ → Space → Coef}
    {F₀ : Space → Coef} {s : ℝ}
    (hF : IsPowerSymbolFlow α 3 F F₀ s) (h0 : ∀ m, hsNormSq m F₀ < ⊤) (m : ℕ) :
    IsHsCurve m F 0 s := by
  rcases le_or_gt 3 m with hm | hm
  · exact h3 m hm F 0 s hF.1 hF.2.1 hF.2.2.1 (by rw [hF.2.2.2]; exact h0 m)
  · exact isHsCurve_mono hm.le hF.1

theorem flow_exists {α : ℝ} (h1 : PowerLocalStatement α) (h2 : PowerConcatStatement α)
    (h4 : PowerAprioriStatement α) {F₀ : Space → Coef}
    (hm0 : AEStronglyMeasurable F₀ volume) (hs0 : IsSolenoidalSymbol F₀)
    (hf0 : hsNormSq 3 F₀ < ⊤) {T M : ℝ} (hT : 0 < T)
    (hH : ∀ s ∈ Icc 0 T, ∀ F, IsPowerSymbolFlow α 3 F F₀ s → ∀ t ∈ Icc 0 s,
      homNormSq 1 (F t) ≤ ENNReal.ofReal M) :
    ∃ F, IsPowerSymbolFlow α 3 F F₀ T := by
  obtain ⟨B, hB⟩ := h4 3 le_rfl M T (hsNormSq 3 F₀).toReal
  obtain ⟨δ, hδ, hloc⟩ := h1 3 le_rfl B
  have hstep : ∀ k : ℕ, ∃ F, IsPowerSymbolFlow α 3 F F₀ (min (k * δ) T) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => F₀, ?_⟩
      have h : min ((0 : ℕ) * δ) T = 0 := by simp [hT.le]
      rw [h]
      exact flow_const hm0 hs0 hf0
    | succ k ih =>
      obtain ⟨F, hF⟩ := ih
      rcases eq_or_lt_of_le (min_le_right ((k : ℝ) * δ) T) with hsT | hsT
      · have h1' : T ≤ (k : ℝ) * δ := min_eq_right_iff.mp hsT
        have h2' : min (((k + 1 : ℕ) : ℝ) * δ) T = T := by
          apply min_eq_right
          push_cast
          nlinarith
        rw [h2']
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
        · exact h2.2 _ _ _ _ hss'
            (h2.1 F G 0 _ _ hs0 (by linarith) hF.1 hGc hF.2.1 hGd hG0)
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

end Breakdown.SmoothFlow.PowerInternal

namespace Breakdown.SmoothFlow

theorem powerFlow_of (α : ℝ) (_hα : 1 < α) (h1 : PowerLocalStatement α)
    (h2 : PowerConcatStatement α) (h3 : PowerPersistStatement α) (h4 : PowerAprioriStatement α) :
    PowerFlowStatement α :=
  ⟨fun _ _ _ hF h0 m => PowerInternal.flow_regular h3 hF h0 m,
    fun _ hm0 hs0 hf0 _ _ hT hH => PowerInternal.flow_exists h1 h2 h4 hm0 hs0 hf0 hT hH⟩

end Breakdown.SmoothFlow
