/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.NovemberOddBridge
public import NavierStokes.Nonuniqueness.Exact.Transport.FirstBridge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# The sizes of the stored rows of the eigenfunction from finite checks

## Motivation

The two bridges of the eigenfunction (`Exact/Transport/NovemberOddBridge.lean`,
`Exact/Transport/FirstBridge.lean`) take sizes of the stored rows as hypotheses: the numerators
of the later columns are at most `2¹¹²` (`EigenRowsFit 112`), the rows of column 0 fit a first
stage (`FirstRows`), and the rows of column 0 have norms `ν`. Which checks on natural numbers,
that the kernel can run on the stored rows, give them?

## The idea

A passed guard check of SymLean (`signedGuardCheck w g n x`) bounds every signed slot of a row
by `2^(g-1)`. So a guard of `113` bits on every stored row gives `EigenRowsFit 112`, and on the
rows of one slot it gives `FirstRows` with `D = 2¹¹²`, because `2 · 301 · 603² · 2⁶³ · 2¹¹²` is
below `2²²⁴`. The norms are sums of the absolute numerators (`slotAbs`) over `2¹²⁰`.

## Main results

* `eigenRowsFit_of_guard` (one example, the stored rows): `EigenRowsFit 112` from 901 guard
  checks.
* `firstRows_of_natAbs_le`, `firstRows_of_guard` (all rows of one slot, at most 301 of them):
  `FirstRows n 300 rows (2 ^ 112)`.
* `sum_abs_firstData_le`, `sum_abs_firstData_mul_le` (all rows): the two norms of rows of one
  slot from sums of natural numbers.

## Relations

`EigenRowsFit`, `eigenRow` (`Exact/Transport/NovemberOddBridge.lean`), `FirstRows`, `firstData`
(`ExactCert/EigenResidual/FirstScalars.lean`), SymLean's `signedGuardCheck`,
`natAbs_signedSlot_le_of_signedGuardCheck`, `slotAbs`, `cast_slotAbs`, `natSum`,
`natSum_eq_sum`. The results are the hypotheses `hfit` of `abs_eigenLaterValue_sub_cosPart_le`
and `hA`, `hB`, `hνa₀`, `hνa₁`, `hνb₀`, `hνb₁` of `abs_firstTransportedValue_sub_le`.

## What stays open

No module runs these checks on the stored rows: the bound `2¹¹²` is a float size, and the
sums of the norms are not computed. The distance of the raw eigenfunction to the stored rows is
not treated here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Exact.EigenResidual

/-- **The stored numerators of the later columns are at most `2¹¹²`** when every stored row
passes the guard of `113` bits. -/
theorem eigenRowsFit_of_guard
    (h : ∀ A < 3, ∀ m < 301, signedGuardCheck 224 113 150 (eigenRow A m) = true) :
    EigenRowsFit 112 := by
  unfold EigenRowsFit
  intro A hA m hm l hl
  have h1 := natAbs_signedSlot_le_of_signedGuardCheck (w := 224) (g := 113) (by norm_num)
    (h A hA m hm) hl
  rw [slotBias_succ 112] at h1
  exact h1

/-- At most 301 rows of one slot of 224 bits with numerators of at most `2¹¹²` fit a first stage
of the odd layout with 300 radial modes. -/
theorem firstRows_of_natAbs_le {n : ℕ} (hn : n ≤ 301) {rows : ℕ → ℕ}
    (hlt : ∀ m < n, rows m < 2 ^ 224)
    (hb : ∀ m < n, (signedSlot 224 0 (rows m)).natAbs ≤ 2 ^ 112) :
    FirstRows n 300 rows (2 ^ 112) := by
  refine ⟨hlt, hb, ?_⟩
  calc 2 * n * ((2 * 300 + 3) ^ 2 * 2 ^ 63) * 2 ^ 112 ≤
        2 * 301 * ((2 * 300 + 3) ^ 2 * 2 ^ 63) * 2 ^ 112 := by gcongr
    _ < 2 ^ 224 := by norm_num

/-- At most 301 rows of one slot of 224 bits that pass the guard of `113` bits fit a first stage
of the odd layout with 300 radial modes. -/
theorem firstRows_of_guard {n : ℕ} (hn : n ≤ 301) {rows : ℕ → ℕ}
    (hlt : ∀ m < n, rows m < 2 ^ 224)
    (h : ∀ m < n, signedGuardCheck 224 113 1 (rows m) = true) :
    FirstRows n 300 rows (2 ^ 112) := by
  refine firstRows_of_natAbs_le hn hlt fun m hm ↦ ?_
  have h1 := natAbs_signedSlot_le_of_signedGuardCheck (w := 224) (g := 113) (by norm_num)
    (h m hm) Nat.zero_lt_one
  rw [slotBias_succ 112] at h1
  exact h1

/-- The number of a row of one slot has the absolute value of its numerator over `2¹²⁰`. -/
theorem abs_firstData (rows : ℕ → ℕ) (m : ℕ) :
    |firstData rows m| = ((slotAbs 224 0 (rows m) : ℕ) : ℝ) / 2 ^ 120 := by
  have h1 : ((slotAbs 224 0 (rows m) : ℕ) : ℝ) = |(signedSlot 224 0 (rows m) : ℝ)| := by
    have := cast_slotAbs 224 0 (rows m)
    rw [← Int.cast_abs, ← this]
    rfl
  rw [firstData, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120), h1]

/-- **The norm of rows of one slot**: the sum of the absolute numbers is the sum of the absolute
numerators over `2¹²⁰`, so it is at most `C / 2¹²⁰` when that sum is at most `C`. -/
theorem sum_abs_firstData_le {n : ℕ} {rows : ℕ → ℕ} {C : ℕ}
    (h : natSum n (fun m ↦ slotAbs 224 0 (rows m)) ≤ C) :
    ∑ m ∈ range n, |firstData rows m| ≤ (C : ℝ) / 2 ^ 120 := by
  have hC : ((natSum n (fun m ↦ slotAbs 224 0 (rows m)) : ℕ) : ℝ) ≤ C := by exact_mod_cast h
  rw [natSum_eq_sum] at hC
  push_cast at hC
  calc ∑ m ∈ range n, |firstData rows m| =
        (∑ m ∈ range n, ((slotAbs 224 0 (rows m) : ℕ) : ℝ)) / 2 ^ 120 := by
        rw [sum_div]
        exact sum_congr rfl fun m _ ↦ abs_firstData rows m
    _ ≤ (C : ℝ) / 2 ^ 120 := div_le_div_of_nonneg_right hC (by positivity)

/-- **The norm of rows of one slot with the weights `2m + 1`** is at most `C / 2¹²⁰` when the
weighted sum of the absolute numerators is at most `C`. -/
theorem sum_abs_firstData_mul_le {n : ℕ} {rows : ℕ → ℕ} {C : ℕ}
    (h : natSum n (fun m ↦ (2 * m + 1) * slotAbs 224 0 (rows m)) ≤ C) :
    ∑ m ∈ range n, |firstData rows m| * ((2 * m + 1 : ℕ) : ℝ) ≤ (C : ℝ) / 2 ^ 120 := by
  have hC : ((natSum n (fun m ↦ (2 * m + 1) * slotAbs 224 0 (rows m)) : ℕ) : ℝ) ≤ C := by
    exact_mod_cast h
  rw [natSum_eq_sum] at hC
  push_cast at hC
  calc ∑ m ∈ range n, |firstData rows m| * ((2 * m + 1 : ℕ) : ℝ) =
        (∑ m ∈ range n, (2 * (m : ℝ) + 1) * ((slotAbs 224 0 (rows m) : ℕ) : ℝ)) / 2 ^ 120 := by
        rw [sum_div]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [abs_firstData]
        push_cast
        ring
    _ ≤ (C : ℝ) / 2 ^ 120 := div_le_div_of_nonneg_right hC (by positivity)

end NavierStokes.Nonuniqueness.Exact.November
