/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.PackedSlots
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Tactic.Ring

/-!
# The band of an exponent, and the mass of a term in a band

## Motivation

A frequency budget in bands of width `Δ` holds its mass at the exponents `0, Δ, 2Δ, …`
(`bandPoly`, `RowExprBudget.lean`). Mass at an exponent `k` may be moved up, so it goes to the
first of these exponents that is at least `k`. Which one is it, and how much mass do the rows
of a term put into one band, as numbers that the kernel computes?

## The idea

The exponent is `b Δ` for the least `b` with `k ≤ b Δ`, that is
`b = ⌈k / Δ⌉ = (k + Δ - 1) / Δ` in natural numbers. A term has rows `k` with degrees `dg k`,
weights `W k` and masses `mass k`, and a common shift `e` of the degrees; its mass in the band
`b` is the sum of `W k · mass k` over the rows whose exponent `dg k + e` has the band `b`.

## Main results

For all `Δ > 0` and all `k`, `b` (scope: all natural numbers).

* `bandIndex Δ k`: the number `(k + Δ - 1) / Δ`, written with `Nat.add`, `Nat.sub`, `Nat.div`
  for the kernel.
* `bandIndex_le_iff`: `bandIndex Δ k ≤ b` if and only if `k ≤ b Δ`.
* `le_bandIndex_mul`, `bandIndex_le_bandIndex`, `bandIndex_mul`: `k ≤ bandIndex Δ k · Δ`, the
  band is monotone in the exponent, and the band of `b Δ` is `b`.
* `termMass Δ rows e dg W mass b`, `termMass_eq_sum` (all weights, masses, degrees and band
  widths): the kernel's sum of the mass of a term in a band, and what it is.

## Relations

`bandPoly` and the band lists are in `RowExprBudget.lean`; `FrequencyBudgetBands.lean` puts the
budget of a series of trigonometric sums into bands with this index, and its band list
`termBands` of a term has the entries `termMass` over a power of two. `natSum` is SymLean's
kernel loop (`CAS/Numerics/PackedSlots.lean`). This module imports no analysis, so that kernel
programs of band sums can use it.

## What stays open

Nothing.
-/

@[expose] public section

namespace PDE.Analysis

/-- The band of the exponent `k` for the band width `Δ`: `(k + Δ - 1) / Δ`, the least `b` with
`k ≤ b Δ` when `Δ > 0`. -/
def bandIndex (Δ k : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add k Δ) 1) Δ

/-- The band index in the usual notation. -/
theorem bandIndex_eq (Δ k : ℕ) : bandIndex Δ k = (k + Δ - 1) / Δ := rfl

/-- **The band of `k` is the least `b` with `k ≤ b Δ`**: for `Δ > 0`, `bandIndex Δ k ≤ b` if
and only if `k ≤ b Δ`. -/
theorem bandIndex_le_iff {Δ : ℕ} (hΔ : 0 < Δ) {k b : ℕ} : bandIndex Δ k ≤ b ↔ k ≤ b * Δ := by
  rw [bandIndex_eq, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hΔ, Nat.succ_mul]
  omega

/-- The exponent `k` is at most the exponent `bandIndex Δ k · Δ` of its band, for `Δ > 0`. -/
theorem le_bandIndex_mul {Δ : ℕ} (hΔ : 0 < Δ) (k : ℕ) : k ≤ bandIndex Δ k * Δ :=
  (bandIndex_le_iff hΔ).mp le_rfl

/-- The band is monotone in the exponent, for every band width. -/
theorem bandIndex_le_bandIndex {Δ j k : ℕ} (h : j ≤ k) : bandIndex Δ j ≤ bandIndex Δ k := by
  rw [bandIndex_eq, bandIndex_eq]
  exact Nat.div_le_div_right (by omega)

/-- The band of the exponent `b Δ` is `b`, for `Δ > 0`. -/
theorem bandIndex_mul {Δ : ℕ} (hΔ : 0 < Δ) (b : ℕ) : bandIndex Δ (b * Δ) = b := by
  refine le_antisymm ((bandIndex_le_iff hΔ).mpr le_rfl) ?_
  have h := le_bandIndex_mul hΔ (b * Δ)
  exact Nat.le_of_mul_le_mul_right h hΔ

/-- The mass of one term in the band `b` of width `Δ`: the sum of `W k · mass k` over the rows
`k < rows` whose exponent `dg k + e` is in the band `b`. Here `dg k` is the degree of the row
`k`, `e` a common shift of the degrees, `W k` the weight of the row and `mass k` its mass. -/
def termMass (Δ rows e : ℕ) (dg W mass : ℕ → ℕ) (b : ℕ) : ℕ :=
  CAS.Numerics.natSum rows fun k ↦
    cond (Nat.beq (bandIndex Δ (Nat.add (dg k) e)) b) (Nat.mul (W k) (mass k)) 0

/-- **The mass of a term in a band as a sum.** For all natural weights, masses and degrees:
`termMass Δ rows e dg W mass b` is the sum of `W k · mass k` over the rows `k < rows` with
`bandIndex Δ (dg k + e) = b`. -/
theorem termMass_eq_sum (Δ rows e : ℕ) (dg W mass : ℕ → ℕ) (b : ℕ) :
    termMass Δ rows e dg W mass b =
      ∑ k ∈ (Finset.range rows).filter (fun k ↦ bandIndex Δ (dg k + e) = b), W k * mass k := by
  rw [termMass, CAS.Numerics.natSum_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.add_eq, Nat.mul_eq]
  by_cases hk : bandIndex Δ (dg k + e) = b
  · rw [ite_eq_left hk, hk, Nat.beq_refl, Bool.cond_true]
  · have hbeq : Nat.beq (bandIndex Δ (dg k + e)) b = false :=
      Bool.eq_false_iff.mpr fun h ↦ hk (Nat.eq_of_beq_eq_true h)
    rw [ite_eq_right hk, hbeq, Bool.cond_false]

end PDE.Analysis
