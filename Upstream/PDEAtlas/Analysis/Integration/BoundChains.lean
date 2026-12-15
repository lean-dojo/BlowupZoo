/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.Interval.Set.Basic

/-!
# Bounds passed along a chain of rows

## Motivation

A walk over a range of heights `(t_s, t_e]` that bounds an upper function `Up` from below and a
mass `Wm` from above (as PDEAtlas's `shearHolderWalk` does) splits into a chain of stored rows,
one segment a check: each row carries its height `t`, a bound `U` of `Up(t)` and a bound `M` of
`Wm(t)`. The bound of `Up` passes upwards along the chain, the bound of `Wm` downwards, and each
segment gives a property `P` on its heights from the two bounds at its ends. This file proves the
induction once, for any type of rows and any check of a step.

## Main results

* `bounds_of_chain`: if every step of the chain `s :: rows` to its last row `e` passes, then
  `Up(t_e) ≤ U_e` from `Up(t_s) ≤ U_s`, `Wm(t_s) ≤ M_s` from `Wm(t_e) ≤ M_e`, and `P` holds on
  `(t_s, t_e]`.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace PDE.Analysis

/-- **Bounds passed along a chain of rows.** Rows of a type `α` carry a height `t`, a bound `U` of
a function `Up` passed up and a bound `M` of a function `Wm` passed down. If every step
`r₀ :: r₁ :: _` that passes `stepOk` passes `U` from `r₀` to `r₁`, passes `M` from `r₁` to `r₀`
and gives `P` on `(t r₀, t r₁]` from both, and the suffixes `rows.drop k` of the chain `s :: rows`
with the last row `e` pass, then `U` holds at `e`, `M` at `s` and `P` on `(t s, t e]`. -/
theorem bounds_of_chain {α : Type*} {t U M : α → ℚ} {stepOk : List α → Bool}
    {Up Wm : ℝ → ℝ≥0∞} {P : ℝ → Prop}
    (hstep : ∀ r₀ r₁ rest, stepOk (r₀ :: r₁ :: rest) = true →
      (Up (t r₀) ≤ ENNReal.ofReal (U r₀) → Up (t r₁) ≤ ENNReal.ofReal (U r₁)) ∧
      (Wm (t r₁) ≤ ENNReal.ofReal (M r₁) → Wm (t r₀) ≤ ENNReal.ofReal (M r₀)) ∧
      (Up (t r₀) ≤ ENNReal.ofReal (U r₀) → Wm (t r₁) ≤ ENNReal.ofReal (M r₁) →
        ∀ A ∈ Ioc (t r₀ : ℝ) (t r₁), P A))
    {s e : α} {rows : List α}
    (h : ∀ k < rows.length, stepOk ((s :: rows).drop k) = true)
    (hl : (s :: rows).getLast? = some e)
    (hU : Up (t s) ≤ ENNReal.ofReal (U s)) (hW : Wm (t e) ≤ ENNReal.ofReal (M e)) :
    Up (t e) ≤ ENNReal.ofReal (U e) ∧ Wm (t s) ≤ ENNReal.ofReal (M s) ∧
      ∀ A ∈ Ioc (t s : ℝ) (t e), P A := by
  induction rows generalizing s with
  | nil =>
    obtain rfl : s = e := by simpa using hl
    exact ⟨hU, hW, fun A hA ↦ absurd hA.2 (not_le.2 hA.1)⟩
  | cons r rest ih =>
    obtain ⟨hUp, hWd, hE⟩ := hstep s r rest (by simpa using h 0 (by simp))
    obtain ⟨hUe, hW₁, hE'⟩ := ih (s := r) (fun k hk ↦ by
      simpa using h (k + 1) (by simpa using hk)) (by simpa using hl) (hUp hU)
    refine ⟨hUe, hWd hW₁, fun A hA ↦ ?_⟩
    rcases le_or_gt A (t r) with hA₁ | hA₁
    · exact hE hU hW₁ A ⟨hA.1, hA₁⟩
    · exact hE' A ⟨hA₁, hA.2⟩

end PDE.Analysis
