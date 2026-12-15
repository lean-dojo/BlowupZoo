/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Analysis.Integration.CellSums
import PDE.Numerics.Certificates.CellPairs.Mesh

/-!
# Chains of cells with stored partial sums

## Motivation

A cell walk (`PDE.Analysis.cellWalk`) checks a bound of `∫⁻ x in Ioc a b, F x` in one
evaluation, which is one long check of the kernel when the cells are expensive. A chain stores the
nodes `z₀, z₁, …` of the walk with the partial sums `S₀, S₁, …` of the cell bounds, so that each
cell is a check of its own, and it gives a bound at every node,
`∫⁻ x in Ioc z₀ z_m, F x ≤ (S_m - S₀)/2^K`.

A table of windows `(a, t)`, a bound `t` for each end `a`, is checked against the rows in one pass
over both lists: each window takes the first row `(z, S)` with `a ≤ z`.

## Main definitions

* `chainStepOk cell rows`: the first cell `(z₀, z₁]` of the chain `rows` has the bound `S₁ - S₀`,
  and `S₀ ≤ S₁`.
* `windowsOk cap rows ws`: each window `(a, t)` of `ws` passes `cap S t` at the first row `(z, S)`
  of `rows` with `a ≤ z`.

## Main results

* `lintegral_le_of_chainStepOk`: if every suffix of the chain passes `chainStepOk`, then at every
  row `(z_m, S_m)` the integral over `(z₀, z_m]` is at most `(S_m - S₀)/2^K`.
* `exists_mem_of_windowsOk`: every window `(a, t)` has a row `(z, S)` with `a ≤ z` and `cap S t`.
* `forall_lt_add_of_forall_range'`: joins checks of the indices below `i` and in `[i, i + n)`, so
  that the steps of a chain can be checked in parts.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PDE.Analysis

/-- The check of the first cell of a chain `(z₀, S₀), (z₁, S₁), …`: the cell `(z₀, z₁]` has the
bound `S₁ - S₀` and the partial sums do not decrease. A chain of fewer than two rows passes. -/
def chainStepOk (cell : ℚ → ℚ → Option ℤ) : List (ℚ × ℤ) → Bool
  | (z₀, S₀) :: (z₁, S₁) :: _ => cell z₀ z₁ == some (S₁ - S₀) && decide (S₀ ≤ S₁)
  | _ => true

/-- **Soundness of a chain.** If the cell bounds are sound and the suffixes `rows.drop k` of the
chain `(z₀, S₀) :: rows` pass `chainStepOk`, then every row `(z, S)` of the chain has `S₀ ≤ S` and
`∫⁻ x in Ioc z₀ z, F x ≤ (S - S₀)/2^K`. The nodes need not increase. -/
theorem lintegral_le_of_chainStepOk {F : ℝ → ℝ≥0∞} {K : ℕ} {cell : ℚ → ℚ → Option ℤ}
    (hcell : ∀ (l u : ℚ) (n : ℤ), cell l u = some n →
      ∫⁻ x in Ioc (l : ℝ) u, F x ≤ ENNReal.ofReal (n / 2 ^ K))
    {z₀ : ℚ} {S₀ : ℤ} {rows : List (ℚ × ℤ)}
    (h : ∀ k < rows.length, chainStepOk cell (((z₀, S₀) :: rows).drop k) = true) :
    ∀ r ∈ (z₀, S₀) :: rows,
      S₀ ≤ r.2 ∧ ∫⁻ x in Ioc (z₀ : ℝ) r.1, F x ≤ ENNReal.ofReal ((r.2 - S₀) / 2 ^ K) := by
  induction rows generalizing z₀ S₀ with
  | nil =>
    intro r hr
    obtain rfl := List.mem_singleton.1 hr
    simp
  | cons r₁ rest ih =>
    obtain ⟨z₁, S₁⟩ := r₁
    have h0 := h 0 (by simp)
    simp only [List.drop_zero, chainStepOk, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h0
    obtain ⟨hc, hS⟩ := h0
    have ih' := ih (z₀ := z₁) (S₀ := S₁) fun k hk ↦ by
      simpa using h (k + 1) (by simpa using hk)
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · simp
    obtain ⟨hS', hI⟩ := ih' r hr
    refine ⟨hS.trans hS', ?_⟩
    have h₁ : (0 : ℝ) ≤ ((S₁ - S₀ : ℤ) : ℝ) / 2 ^ K := by
      have : (0 : ℝ) ≤ ((S₁ - S₀ : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hS
      positivity
    have h₂ : (0 : ℝ) ≤ ((r.2 : ℝ) - S₁) / 2 ^ K := by
      have : (0 : ℝ) ≤ (r.2 : ℝ) - S₁ := sub_nonneg.2 (by exact_mod_cast hS')
      positivity
    calc ∫⁻ x in Ioc (z₀ : ℝ) r.1, F x
        ≤ (∫⁻ x in Ioc (z₀ : ℝ) z₁, F x) + ∫⁻ x in Ioc (z₁ : ℝ) r.1, F x :=
          lintegral_Ioc_le_add F
      _ ≤ ENNReal.ofReal (((S₁ - S₀ : ℤ) : ℝ) / 2 ^ K) +
            ENNReal.ofReal (((r.2 : ℝ) - S₁) / 2 ^ K) :=
          add_le_add (hcell _ _ _ hc) hI
      _ = ENNReal.ofReal (((r.2 : ℝ) - S₀) / 2 ^ K) := by
        rw [← ENNReal.ofReal_add h₁ h₂]
        congr 1
        push_cast
        ring

/-- A property of the naturals below `i + n` from the naturals below `i` and those of
`List.range' i n`. -/
theorem forall_lt_add_of_forall_range' {P : ℕ → Prop} {i n : ℕ} (h₁ : ∀ k < i, P k)
    (h₂ : List.Forall P (List.range' i n)) : ∀ k < i + n, P k :=
  CAS.Numerics.CellPairs.forall_lt_add h₁ fun k hk ↦
    List.forall_iff_forall_mem.1 h₂ _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)

/-- The check of the windows `(a, t)` against the rows `(z, S)` of a chain, both in increasing
order: each window passes `cap S t` at the first row with `a ≤ z`, and the next windows start from
that row. -/
def windowsOk {β γ : Type*} (cap : β → γ → Bool) : List (ℚ × β) → List (ℚ × γ) → Bool
  | _, [] => true
  | rows, (a, t) :: ws =>
    match rows.dropWhile fun r ↦ decide (r.1 < a) with
    | [] => false
    | r :: rs => cap r.2 t && windowsOk cap (r :: rs) ws

/-- **Soundness of the window check**: every window `(a, t)` has a row `(z, S)` with `a ≤ z` and
`cap S t`. The lists need not be ordered. -/
theorem exists_mem_of_windowsOk {β γ : Type*} {cap : β → γ → Bool} {rows : List (ℚ × β)}
    {ws : List (ℚ × γ)} (h : windowsOk cap rows ws = true) :
    ∀ w ∈ ws, ∃ r ∈ rows, w.1 ≤ r.1 ∧ cap r.2 w.2 = true := by
  induction ws generalizing rows with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨a, t⟩ := w
    simp only [windowsOk] at h
    split at h
    · simp at h
    · rename_i r rs hd
      simp only [Bool.and_eq_true] at h
      have hsub : ∀ x ∈ r :: rs, x ∈ rows := fun x hx ↦
        (List.dropWhile_sublist _).subset (hd ▸ hx)
      have ha : a ≤ r.1 := by
        have := List.head?_dropWhile_not (fun r : ℚ × β ↦ decide (r.1 < a)) rows
        rw [hd] at this
        simpa using this
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨r, hsub r (List.mem_cons_self ..), ha, h.1⟩
      · obtain ⟨r', hr', h'⟩ := ih h.2 w hw
        exact ⟨r', hsub r' hr', h'⟩

end PDE.Analysis
