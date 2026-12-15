/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Upstream.PDEAtlas.Analysis.Integration.CellChains

/-!
# The value of a cell walk from its stored nodes

## Motivation

The kernel evaluates a cell walk (`PDE.Analysis.cellWalk`) with the nodes `min (next w) e` as
terms that it does not share, so the cost of a long walk grows faster than the number of its cells.
The stored nodes `w₀, w₁, …, e` of the walk with the partial sums `S₀, S₁, …` of its cell bounds,
a chain of cells (`chainStepOk`) whose nodes are those of the walk, give the value of the walk
from checks of one cell each, on stored rationals.

## Main definitions

* `walkStepOk next cell e rows`: the walk to `e` takes the first cell `(w₀, w₁]` of the stored
  walk `rows`, and the cell passes `chainStepOk cell`.

## Main results

* `cellWalk_eq_of_walkStepOk`: if every suffix of the stored walk passes `walkStepOk`, its first
  row is `(w₀, S₀)` and its last row is `(e, S)`, the walk from `w₀` with the sum `S₀` returns
  `S`, for any fuel at least the number of its rows.
-/

@[expose] public section

namespace PDE.Analysis

/-- The check of the first step of a stored walk `(w₀, S₀), (w₁, S₁), …` to `e`: `w₀ < e`, the
walk goes on to `w₁ = min (next w₀) e > w₀`, and the walk passes `chainStepOk cell`: the cell
`(w₀, w₁]` has the bound `S₁ - S₀ ≥ 0`. A walk of fewer than two rows passes. -/
def walkStepOk (next : ℚ → ℚ) (cell : ℚ → ℚ → Option ℤ) (e : ℚ) : List (ℚ × ℤ) → Bool
  | (w₀, S₀) :: (w₁, S₁) :: rows =>
    decide (w₀ < e) && decide (w₁ = min (next w₀) e) && decide (w₀ < w₁) &&
      chainStepOk cell ((w₀, S₀) :: (w₁, S₁) :: rows)
  | _ => true

/-- **The value of a walk from its stored nodes.** If every suffix of the stored walk `W` passes
`walkStepOk next cell e`, its first row is `(w₀, S₀)` and its last row is `(e, S)`, then the walk
from `w₀` with the sum `S₀` and fuel at least the number of rows returns `S`. -/
theorem cellWalk_eq_of_walkStepOk {next : ℚ → ℚ} {cell : ℚ → ℚ → Option ℤ} {e : ℚ}
    {W : List (ℚ × ℤ)} {w₀ : ℚ} {S₀ S : ℤ}
    (h : ∀ k < W.length, walkStepOk next cell e (W.drop k) = true)
    (hhead : W.head? = some (w₀, S₀)) (hlast : W.getLast? = some (e, S)) {fuel : ℕ}
    (hfuel : W.length ≤ fuel) : cellWalk next cell fuel w₀ e S₀ = some S := by
  induction W generalizing w₀ S₀ fuel with
  | nil => simp at hhead
  | cons r rows ih =>
    obtain rfl : r = (w₀, S₀) := by simpa using hhead
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    cases rows with
    | nil =>
      obtain ⟨rfl, rfl⟩ : w₀ = e ∧ S₀ = S := by simpa using hlast
      simp [cellWalk]
    | cons r₁ rest =>
      obtain ⟨w₁, S₁⟩ := r₁
      have h0 := h 0 (by simp)
      simp only [List.drop_zero, walkStepOk, chainStepOk, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h0
      obtain ⟨⟨⟨he, hw⟩, hlt⟩, hc, hS⟩ := h0
      have ih' := ih (w₀ := w₁) (S₀ := S₁) (fuel := f) (fun k hk ↦ by
        simpa using h (k + 1) (by simpa using hk)) rfl (by simpa using hlast)
        (by simp at hfuel ⊢; omega)
      rw [cellWalk, ite_eq_right (not_le.2 he)]
      simp only [← hw, ite_eq_left hlt, hc, ite_eq_left (sub_nonneg.2 hS), add_sub_cancel]
      exact ih'

end PDE.Analysis
