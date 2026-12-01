/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Uniqueness.RegUniqueAux3
public import PDE.Analysis.Complex.Definitions

/-!
# Solutions of the Duhamel formula can be joined and restricted

## Motivation

The solution on the Fourier side is built on short time intervals, whose length depends on
the size of the datum, and then continued. For that, two solutions that match at a common
time must form one solution. This module proves it. It serves the continuation step in the
regularity of mild solutions on `ℝ³`, in the analogue with fractional dissipation
(question `unforced`).

## The idea

`IsPowerMildSymbol α F a b` says that at every frequency
`F(t) = e^{-(t-a)L} F(a) + ∫ₐᵗ e^{-(t-s)L} N(F(s)) ds` for `t` in `[a, b]`, with
`L = (2π|ξ|)^{2α}`. If `F` satisfies this on `[a, b]` and `G` on `[b, c]` with `G(b) = F(b)`,
insert the formula for `F(b)` into the formula for `G(t)`. The heat factor is multiplicative
in the time, so the two integrals join into one integral from `a` to `t`. Restriction to a
shorter interval is immediate.

## Main results

* **all** `Breakdown.SmoothFlow.powerConcat`: `PowerConcatStatement α` (the hypothesis `α > 1`
  is not used): if `a ≤ b ≤ c`, `F` and `G` are curves in the Sobolev class of order three on
  `[a, b]` and `[b, c]` with the Duhamel formula and `G b = F b`, then the curve that is `F`
  for `t ≤ b` and `G` after has the Duhamel formula on `[a, c]`; and the Duhamel formula on
  `[a, b]` restricts to `[a, b']` for `b' ≤ b`.

The 4 private declarations are continuity and multiplicativity of the heat symbol and the two
parts of the statement.

## Relations

`Breakdown.SmoothFlow.PowerConcatStatement` is defined in
`NavierStokes.Unforced.Frac.StSpaceReg`; the module uses
`NavierStokes.Unforced.Uniqueness.RegUniqueAux3`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of
`Breakdown.SmoothFlow.powerFlow_of`.

## What stays open

Nothing: the statement is proved for every `α`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

namespace PowerInternal

private lemma powerHeatSymbol_mul (α t b s : ℝ) (ξ : Space) :
    ((powerHeatSymbol α (t - b) ξ : ℝ) : ℂ) * ((powerHeatSymbol α (b - s) ξ : ℝ) : ℂ) =
      ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  simp only [powerHeatSymbol, ← Real.exp_add]
  congr 1
  ring

private theorem isPowerMildSymbol_concat {α : ℝ} {F G : ℝ → Space → Coef} {a b c : ℝ}
    (hab : a ≤ b) (_hbc : b ≤ c) (hF3 : IsHsCurve 3 F a b) (hG3 : IsHsCurve 3 G b c)
    (hF : IsPowerMildSymbol α F a b) (hG : IsPowerMildSymbol α G b c) (hFG : G b = F b) :
    IsPowerMildSymbol α (fun t => if t ≤ b then F t else G t) a c := by
  have hHG : ∀ s ∈ Icc b c, (if s ≤ b then F s else G s) = G s := by
    intro s hs
    by_cases h : s ≤ b
    · rw [ite_eq_left h, le_antisymm h hs.1, hFG]
    · rw [ite_eq_right h]
  intro t ht ξ
  simp only [ite_eq_left hab]
  by_cases htb : t ≤ b
  · rw [ite_eq_left htb, hF t ⟨ht.1, htb⟩ ξ]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [ite_eq_left (hs.2.trans htb)]
  · have hbt : b ≤ t := (not_le.1 htb).le
    have hI1 : IntervalIntegrable (fun s => ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) •
        nonlinSymbol (if s ≤ b then F s else G s) ξ) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      refine (((powerHeat_continuous_sub α t ξ).continuousOn).smul
        (continuousOn_nonlinSymbol hF3 ξ)).congr fun s hs => ?_
      simp only [ite_eq_left hs.2]
      rfl
    have hI2 : IntervalIntegrable (fun s => ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) •
        nonlinSymbol (if s ≤ b then F s else G s) ξ) volume b t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hbt]
      refine ((((powerHeat_continuous_sub α t ξ).continuousOn).smul
        (continuousOn_nonlinSymbol hG3 ξ)).mono (Icc_subset_Icc le_rfl ht.2)).congr
        fun s hs => ?_
      simp only [hHG s ⟨hs.1, hs.2.trans ht.2⟩]
      rfl
    have e1 : ∫ s in a..b, ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) •
        nonlinSymbol (if s ≤ b then F s else G s) ξ =
        ∫ s in a..b, ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hab] at hs
      simp only [ite_eq_left hs.2]
    have e2 : ∫ s in b..t, ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) •
        nonlinSymbol (if s ≤ b then F s else G s) ξ =
        ∫ s in b..t, ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (G s) ξ := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hbt] at hs
      simp only [hHG s ⟨hs.1, hs.2.trans ht.2⟩]
    have e3 : ((powerHeatSymbol α (t - b) ξ : ℝ) : ℂ) •
        ∫ s in a..b, ((powerHeatSymbol α (b - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ =
        ∫ s in a..b, ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ := by
      rw [← intervalIntegral.integral_smul]
      congr 1
      funext s
      rw [smul_smul, powerHeatSymbol_mul]
    rw [ite_eq_right htb, hG t ⟨hbt, ht.2⟩ ξ, hFG, hF b ⟨hab, le_rfl⟩ ξ,
      ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, e1, e2, smul_add, smul_smul,
      powerHeatSymbol_mul, e3, add_assoc]

private theorem isPowerMildSymbol_restrict {α : ℝ} {F : ℝ → Space → Coef} {a b b' : ℝ}
    (hb : b' ≤ b) (hF : IsPowerMildSymbol α F a b) : IsPowerMildSymbol α F a b' :=
  fun t ht ξ => hF t ⟨ht.1, ht.2.trans hb⟩ ξ

end PowerInternal

theorem powerConcat (α : ℝ) (_hα : 1 < α) : PowerConcatStatement α :=
  ⟨fun _ _ _ _ _ hab hbc hF3 hG3 hF hG hFG =>
      PowerInternal.isPowerMildSymbol_concat hab hbc hF3 hG3 hF hG hFG,
    fun _ _ _ _ hb hF => PowerInternal.isPowerMildSymbol_restrict hb hF⟩

end Breakdown.SmoothFlow
