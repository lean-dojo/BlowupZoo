/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# An integer near a unit times a stored integer

## Motivation

A kernel program computes a large integer `ρ` in batches and stores only the leading part of
each batch: the check of a batch `t` is `|P t - u · s t| ≤ u` for a unit `u`, the partial sum
`P t` and the stored integer `s t`. A second check bounds the sum `τ` of the stored integers.
What do the checks say about the sum `ρ` of the partial sums?

## The idea

The distances of the batches add up, so `|ρ - u τ| ≤ nb · u` for `nb` batches. Then `ρ` lies
between `u (τ - nb)` and `u (τ + nb)`, and bounds of `τ` carry over, because `u ≥ 0`.

## Main results

* `abs_sum_sub_mul_sum_le` (scope: all integer sequences `P`, `s`, all units `u`, all numbers
  of batches): if `|P t - u · s t| ≤ u` for every batch `t < nb`, then
  `|∑ P t - u · ∑ s t| ≤ nb · u`.
* `mul_sub_le_and_le_mul_add_of_abs_sub_mul_le` (all integers `ρ`, `τ`, `L`, `U`, `N` and every
  unit `u ≥ 0`): from `|ρ - u τ| ≤ N · u` and `L ≤ τ ≤ U`, `u (L - N) ≤ ρ ≤ u (U + N)`.
* `mul_sub_le_and_le_mul_add_of_abs_sub_le`, `abs_le_mul_add_of_abs_sub_le` (all integers, the
  unit `2^r`, in the real numbers): the same for a power of two, with `N` given as a real
  number, and its case `|τ| ≤ C`, which gives `|ρ| ≤ 2^r (C + N)`.

## Relations

Used for the stored totals of the batches of mass pairings of the stored odd fields
(`NavierStokes/Nonuniqueness/ExactCert/OddFields/CrossFinal.lean` in BlowupZoo), where `ρ` is
a sum of row Gram entries, the unit is `2²⁷²` and `N = 76` is the number of batches; also by
`abs_sum_sub_storedGram_le` (`NavierStokes/Nonuniqueness/Exact/OddFields/GradientTotal.lean`)
and `gramPhiRawOdd_enclosure` (`ExactCert/OddMatrix/MassEnclosure.lean`). The first
statement is the step that `abs_rowSumOf_sub_le` (`Exact/Trial/MassFinal.lean`),
`abs_gradRowSumOf_sub_le` (`Exact/Trial/GradRowSums.lean`) and level 8's
`abs_evenMassRowSum_sub_le` (`Profile/FiniteRank/EvenMass/Final.lean`) each prove for their
own sums; they are not rewritten here. Mathlib has the steps (`Finset.abs_sum_le_sum_abs`,
`abs_le`, `mul_le_mul_of_nonneg_left`) and no statement of these shapes. BlowupZoo's staged
`abs_sum_range_le_mul`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/ModeFormBounds.lean`) is the bound
`|∑ f| ≤ n c` for real terms `|f i| ≤ c`, with the two steps of the first statement here; and
`PDE.Analysis.abs_le_mul_add_of_abs_sub_mul_le`
(`Upstream/PDEAtlas/Analysis/Scalar/ScaledCentre.lean`) at `c = c' = 2^r` is the last statement
here without the casts. Neither link is proved in Lean.

## What stays open

The real forms are stated for a power of two only, which is what the stored values use.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-- **The distances of the batches add up.** For integer sequences `P`, `s` and a unit `u`: if
`|P t - u · s t| ≤ u` for every `t < nb`, then `|∑_{t < nb} P t - u · ∑_{t < nb} s t| ≤ nb · u`.
By the triangle inequality for the sum of the differences. -/
theorem abs_sum_sub_mul_sum_le {nb : ℕ} {P s : ℕ → ℤ} {u : ℤ}
    (h : ∀ t < nb, |P t - u * s t| ≤ u) :
    |∑ t ∈ range nb, P t - u * ∑ t ∈ range nb, s t| ≤ nb * u := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ range nb, |P t - u * s t| ≤ ∑ _t ∈ range nb, u :=
        sum_le_sum fun t ht ↦ h t (mem_range.mp ht)
    _ = nb * u := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **An integer close to a multiple of a stored integer, from bounds of the stored integer.**
For integers with `|ρ - u τ| ≤ N · u`, a unit `u ≥ 0` and `L ≤ τ ≤ U`:
`u (L - N) ≤ ρ ≤ u (U + N)`. -/
theorem mul_sub_le_and_le_mul_add_of_abs_sub_mul_le {ρ τ L U N u : ℤ} (hu : 0 ≤ u)
    (h : |ρ - u * τ| ≤ N * u) (hL : L ≤ τ) (hU : τ ≤ U) :
    u * (L - N) ≤ ρ ∧ ρ ≤ u * (U + N) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hL hu, h1],
    by nlinarith [mul_le_mul_of_nonneg_left hU hu, h2]⟩

/-- **The same for the unit `2^r`, in the real numbers.** For integers with
`|ρ - 2^r τ| ≤ N · 2^r` and `L ≤ τ ≤ U`, `2^r (L - N) ≤ ρ ≤ 2^r (U + N)` as real numbers; the
number `N` is given as a real number `m`. It is the cast of
`mul_sub_le_and_le_mul_add_of_abs_sub_mul_le`. -/
theorem mul_sub_le_and_le_mul_add_of_abs_sub_le {ρ τ L U N : ℤ} {r : ℕ} {m : ℝ}
    (h : |ρ - 2 ^ r * τ| ≤ N * 2 ^ r) (hm : (N : ℝ) = m) (hL : L ≤ τ) (hU : τ ≤ U) :
    (2 : ℝ) ^ r * ((L : ℝ) - m) ≤ (ρ : ℝ) ∧ (ρ : ℝ) ≤ 2 ^ r * ((U : ℝ) + m) := by
  subst hm
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = 2 ^ r := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    positivity
  have hur : (u : ℝ) = 2 ^ r := by
    rw [hu, Int.cast_pow, Int.cast_ofNat]
  rw [← hu] at h
  obtain ⟨hl, hr⟩ := mul_sub_le_and_le_mul_add_of_abs_sub_mul_le hu0 h hL hU
  rw [← hur]
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩

/-- **An integer close to a multiple of a small stored integer is small.** For integers with
`|ρ - 2^r τ| ≤ N · 2^r` and `|τ| ≤ C`, in the real numbers `|ρ| ≤ 2^r (C + N)`; the number `N` is
given as a real number `m`. It is `mul_sub_le_and_le_mul_add_of_abs_sub_le` with `-C ≤ τ ≤ C`. -/
theorem abs_le_mul_add_of_abs_sub_le {ρ τ C N : ℤ} {r : ℕ} {m : ℝ}
    (h : |ρ - 2 ^ r * τ| ≤ N * 2 ^ r) (hm : (N : ℝ) = m) (hC : |τ| ≤ C) :
    |(ρ : ℝ)| ≤ 2 ^ r * ((C : ℝ) + m) := by
  obtain ⟨h1, h2⟩ := mul_sub_le_and_le_mul_add_of_abs_sub_le h hm (abs_le.mp hC).1
    (abs_le.mp hC).2
  rw [Int.cast_neg] at h1
  exact abs_le.mpr ⟨by linarith [h1], h2⟩

end CAS.Numerics
