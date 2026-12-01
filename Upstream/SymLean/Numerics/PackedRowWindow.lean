/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.PackedRowNear
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Windows, combinations and mirrors of packed rows

## Motivation

A kernel program that turns packed rows of one layout into packed rows of another one moves a
row to the middle of a wider window, combines two rows with integer factors, cuts out a window
of slots, sums the absolute values of the slots that it drops, and writes a two-sided row from
the slots of the nonnegative frequencies. The rows come with the proposition `PackedRowNear`.
What does each of these steps do to the entries, to their sizes and to their distance from the
real rows?

## The idea

Every step acts on the entries slot by slot, so every statement is a statement about sums over
ranges of slots.

* Moving a row up by `d` slots moves its entries and the real row; the sums of absolute values
  do not change (`sum_range_ite_sub`).
* An integer combination `a X - b Y` has the entries `a c₁ - b c₂`. Over a scale `σ` with
  `a σ₁ = α σ` and `b σ₂ = β σ` these are `α (c₁ / σ₁) - β (c₂ / σ₂)`, so sizes and distances
  combine with the factors `|α|`, `|β|`.
* The sum of the absolute values of a window of slots is what `zAbsSum` computes on
  `zRestrict` of the row.
* A two-sided row holds `h f` at the slot `K + f` and `± h f` at the slot `K - f`
  (`mirrorCoef`). As an integer it is the row of `h`, moved up by `K` slots, plus or minus the
  row of `h` in the opposite order; for a cosine row the entry `h 0` is counted once.
* A loop of Horner steps by shifts packs its digits in the opposite order, and a slot of a wide
  biased row becomes a digit of a narrow biased row by adding the difference of the two biases.

## Main results

All for every slot width, length, scale and row (scope: all).

* `sum_range_ite_sub`, `sum_range_add_le_sum_range`, `sum_range_le_two_mul_sum_add`: a sum
  over a moved window; a sum over a window against the whole sum; a sum over a window that is
  symmetric about its middle against the sum over its upper half.
* `zFits_of_le`: entries that fit a slot width fit every larger one.
* `zAbsSum_zRestrict_zPack`: `zAbsSum` of a window of a packed row is the sum of the absolute
  values of the entries of the window.
* `PackedRowNear.zUp`: a row moved up by `d` slots, on `N ≥ n + d` slots, is near the moved real
  row, with the same cap and distance.
* `PackedRowNear.exists_mul_sub_mul`: the entries of `a X - b Y`, their size as integers, their
  size over the scale `σ`, and their distance from `α φ - β ψ`.
* `PackedRowNear.exists_entries` (scope: all scales `σ > 0`): the entries of a row near `φ`,
  with the same three facts, the size over the scale being `cap / σ`.
* `natRec_shiftLeft_add`, `natRec_shiftLeft_add_sub`: the loop `acc ← acc · 2 ^ w + e g`,
  `g < n`, is the packed row of the digits `e (n - 1 - k)`; with the digits `e (N - g)` it is
  the packed row of the digits `e (N - (n - 1 - k))`.
* `slot_biased_add_sub_eq_toNat`: a slot of the biased form of a row of width `W` whose entries
  fit the width `w ≤ W`, moved to the bias of the width `w`.
* `mirrorCoef`, `mirrorCoef_of_lt`, `mirrorCoef_self`, `mirrorCoef_of_gt`, `mirrorCoef_eq_zero`,
  `mirrorCoef_reflect`, `mirrorCoef_congr`, `abs_mirrorCoef_le`, `sum_abs_mirrorCoef_le`: the
  two-sided row of a half row, its entries, its exact reflection and its size, entry by entry
  and in the sum.
* `zUp_zPack_sub_zPack_reverse`, `zUp_zPack_add_zPack_reverse_sub`: the two-sided sine row is
  the row moved up by `K` slots less the row in the opposite order; the two-sided cosine row is
  their sum less the entry `h 0` at the slot `K`.

## Relations

`PackedRowNear` (staged, `PackedRowNear.lean`); `zPack`, `zUp`, `zRestrict`, `zAbsSum`, `ZFits`
with `zUp_zPack`, `zPack_extend`, `zPack_truncate`, `zPack_congr`, `zPack_smul`, `zPack_add`,
`zPack_sub`, `zRestrict_zPack`, `zAbsSum_zPack`, `zFits_of_abs_le`, `zPack_biased_toNat`,
`toNat_slots_lt` (`CAS/Numerics/PackedSignedRows.lean`); `packSlots`, `packSlots_succ_low`,
`slot_packed_eq` (`CAS/Numerics/PackedSlots.lean`), `packSlots_congr`
(`CAS/Numerics/PackedWindows.lean`). `natHornerDown_eq_sum` (staged, `NatHorner.lean`) is
Horner's rule for a loop written with `Nat.mul`; `natRec_shiftLeft_add` is the rule for a loop
written with `Nat.shiftLeft`, with the result as a packed row. `sum_range_ite_sub` is the common
form of the private `sum_ite_shift` of PDEAtlas (`TrigLaurentProduct.lean`) and of
`sum_laurentShift_mul` of BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/InverseResidual/OperatorRowMoments.lean`); neither is derived
from it here. The first user is the table of a residual column at a node of the ball rule of
the nonuniqueness proof of Hou, Wang and Yang in BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/OddBall/TableRowSound.lean`).

## What stays open

Rounding a combination and cutting it to a window are not stated for `PackedRowNear`: after a
rounding the user needs the sums over two disjoint windows under one distance, and the
existential entries of `PackedRowNear` do not give that. The user works with the entries that
`PackedRowNear.exists_mul_sub_mul` and `PackedRowNear.exists_entries` hand over. The
combination of two rows of one parity is not stated as a `PackedRowNear` with that parity and a
natural cap: the first user does not need the parity.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-! ### Sums over windows -/

/-- **A sum over a moved window.** For `n + d ≤ N`, the sum over `q < N` of the function that
is `f (q - d)` at the slots `d ≤ q < d + n` and `0` elsewhere is the sum of `f` over
`q < n`. -/
theorem sum_range_ite_sub {M : Type*} [AddCommMonoid M] {n d N : ℕ} (h : n + d ≤ N)
    (f : ℕ → M) :
    ∑ q ∈ range N, (if d ≤ q ∧ q - d < n then f (q - d) else 0) = ∑ q ∈ range n, f q := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : ∑ q ∈ range d, (if d ≤ q ∧ q - d < n then f (q - d) else 0) = 0 :=
    sum_eq_zero fun q hq ↦ ite_eq_right fun hc ↦ absurd hc.1 (not_le.mpr (mem_range.mp hq))
  have h2 : ∑ q ∈ range n, (if d ≤ d + q ∧ d + q - d < n then f (d + q - d) else 0) =
      ∑ q ∈ range n, f q :=
    sum_congr rfl fun q hq ↦ by
      have hc : d ≤ d + q ∧ q < n := ⟨Nat.le_add_right d q, mem_range.mp hq⟩
      rw [Nat.add_sub_cancel_left, ite_eq_left hc]
  have h3 : ∑ q ∈ range e,
      (if d ≤ d + (n + q) ∧ d + (n + q) - d < n then f (d + (n + q) - d) else 0) = 0 :=
    sum_eq_zero fun q _ ↦ ite_eq_right fun hc ↦ by
      have := hc.2
      omega
  rw [show n + d + e = d + (n + e) by omega, sum_range_add, sum_range_add, h1, h2, h3, zero_add,
    add_zero]

/-- **A sum over a window against the whole sum.** For a nonnegative function and a window
`a + L ≤ n`, the sum over the slots `a, …, a + L - 1` is at most the sum over all slots
`q < n`. -/
theorem sum_range_add_le_sum_range {F : ℕ → ℝ} (h0 : ∀ q, 0 ≤ F q) {a L n : ℕ}
    (h : a + L ≤ n) : ∑ q ∈ range L, F (a + q) ≤ ∑ q ∈ range n, F q := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : 0 ≤ ∑ q ∈ range a, F q := sum_nonneg fun q _ ↦ h0 q
  have h2 : 0 ≤ ∑ q ∈ range e, F (a + (L + q)) := sum_nonneg fun q _ ↦ h0 _
  rw [Nat.add_assoc, sum_range_add, sum_range_add]
  linarith

/-- **A sum over a window that is symmetric about its middle.** If `F (2K - x) = F x` for
`x ≤ 2K` and `F` is nonnegative, the sum over the `2K + 1` slots is at most twice the sum over
the upper half `K, …, 2K`. -/
theorem sum_range_le_two_mul_sum_add {F : ℕ → ℝ} {K : ℕ}
    (hF : ∀ x ≤ 2 * K, F (2 * K - x) = F x) (h0 : ∀ x, 0 ≤ F x) :
    ∑ x ∈ range (2 * K + 1), F x ≤ 2 * ∑ f ∈ range (K + 1), F (K + f) := by
  have h1 : ∑ x ∈ range K, F x = ∑ j ∈ range K, F (K + (j + 1)) := by
    rw [← sum_range_reflect (fun j ↦ F (K + (j + 1))) K]
    exact sum_congr rfl fun x hx ↦ by
      have hx' := mem_range.mp hx
      rw [← hF x (by omega), show 2 * K - x = K + (K - 1 - x + 1) by omega]
  have h2 : ∑ f ∈ range (K + 1), F (K + f) = ∑ j ∈ range K, F (K + (j + 1)) + F (K + 0) :=
    sum_range_succ' (fun f ↦ F (K + f)) K
  have h3 : ∑ x ∈ range (2 * K + 1), F x =
      ∑ x ∈ range K, F x + ∑ f ∈ range (K + 1), F (K + f) := by
    rw [show 2 * K + 1 = K + (K + 1) by omega]
    exact sum_range_add F K (K + 1)
  have h4 := h0 (K + 0)
  rw [h3, h1, h2]
  linarith

/-! ### Slot widths and windows of packed rows -/

/-- Entries that fit slots of width `w` fit slots of every width `W ≥ w`. -/
theorem zFits_of_le {w W n : ℕ} (hwW : w ≤ W) {c : ℕ → ℤ} (h : ZFits w n c) : ZFits W n c := by
  have hpow : (2 : ℤ) ^ (w - 1) ≤ 2 ^ (W - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  intro q hq
  obtain ⟨h1, h2⟩ := h q hq
  exact ⟨by linarith, by linarith⟩

/-- **The sum of the absolute values of a window of slots.** For entries `|c q| ≤ 2 ^ g`,
`q < n`, with `g + 1 < W`, a window `a + L ≤ n` and `L 2 ^ g < 2 ^ W - 1`: `zAbsSum W L` of the
window `zRestrict W n a L` of the row of `c` is `∑ q < L, |c (a + q)|`. -/
theorem zAbsSum_zRestrict_zPack {W n a L g : ℕ} (hg : g + 1 < W) {c : ℕ → ℤ}
    (hc : ∀ q < n, |c q| ≤ 2 ^ g) (haL : a + L ≤ n) (hL : L * 2 ^ g < 2 ^ W - 1) :
    (zAbsSum W L (zRestrict W n a L (zPack W n c)) : ℤ) = ∑ q ∈ range L, |c (a + q)| := by
  have hW : 0 < W := by omega
  rw [zRestrict_zPack hW (zFits_of_abs_le hg hc) haL]
  exact zAbsSum_zPack hg (fun q hq ↦ hc (a + q) (by omega)) hL

/-! ### Packed rows near real rows: moving up and combining -/

namespace PackedRowNear

variable {W n r cap : ℕ} {σ ε : ℝ} {X : ℤ} {φ : ℕ → ℝ}

/-- **A packed row moved up by `d` slots.** If `X` is a packed row of `n` slots near `φ`, then
`zUp W d X`, as a row of `N ≥ n + d` slots, is near the real row that is `φ (q - d)` at the
slots `d ≤ q < d + n` and `0` elsewhere, with the same scale, cap and distance. The occupied
slots have the parity of `r + d`. -/
protected theorem zUp (h : PackedRowNear W n σ r cap X φ ε) (d : ℕ) {N : ℕ} (hN : n + d ≤ N) :
    PackedRowNear W N σ ((r + d) % 2) cap (zUp W d X)
      (fun q ↦ if d ≤ q ∧ q - d < n then φ (q - d) else 0) ε := by
  obtain ⟨c, rfl, hr, hcap, hε⟩ := h
  have h1 : zUp W d (zPack W n c) =
      zPack W N fun q ↦ if d ≤ q ∧ q - d < n then c (q - d) else 0 := by
    have hext : zPack W N (fun q ↦ if d ≤ q ∧ q - d < n then c (q - d) else 0) =
        zPack W (n + d) fun q ↦ if d ≤ q ∧ q - d < n then c (q - d) else 0 :=
      zPack_extend hN fun q hq _ ↦ ite_eq_right fun hc ↦ by
        have := hc.2
        omega
    have hcongr : ∀ q < n + d, (if d ≤ q then c (q - d) else 0) =
        if d ≤ q ∧ q - d < n then c (q - d) else 0 := by
      intro q hq
      by_cases hdq : d ≤ q
      · have hc : d ≤ q ∧ q - d < n := ⟨hdq, by omega⟩
        rw [ite_eq_left hdq, ite_eq_left hc]
      · have hc : ¬(d ≤ q ∧ q - d < n) := fun hc ↦ hdq hc.1
        rw [ite_eq_right hdq, ite_eq_right hc]
    rw [zUp_zPack, hext]
    exact zPack_congr hcongr
  have h2 : ∀ q, (if d ≤ q ∧ q - d < n then c (q - d) else 0) ≠ 0 → q % 2 = (r + d) % 2 := by
    intro q hq
    by_cases hc : d ≤ q ∧ q - d < n
    · rw [ite_eq_left hc] at hq
      have hpar := hr (q - d) hq
      have hdq := hc.1
      omega
    · rw [ite_eq_right hc] at hq
      exact absurd rfl hq
  have h3 : ∑ q ∈ range N, |if d ≤ q ∧ q - d < n then c (q - d) else 0| ≤ (cap : ℤ) := by
    have e : ∑ q ∈ range N, |if d ≤ q ∧ q - d < n then c (q - d) else 0| =
        ∑ q ∈ range n, |c q| := by
      rw [← sum_range_ite_sub hN fun q ↦ |c q|]
      exact sum_congr rfl fun q _ ↦ by rw [apply_ite abs, abs_zero]
    exact e.le.trans hcap
  have h4 : ∑ q ∈ range N,
      |((if d ≤ q ∧ q - d < n then c (q - d) else 0 : ℤ) : ℝ) / σ -
        (if d ≤ q ∧ q - d < n then φ (q - d) else 0)| ≤ ε := by
    have e : ∑ q ∈ range N,
        |((if d ≤ q ∧ q - d < n then c (q - d) else 0 : ℤ) : ℝ) / σ -
          (if d ≤ q ∧ q - d < n then φ (q - d) else 0)| =
        ∑ q ∈ range n, |(c q : ℝ) / σ - φ q| := by
      rw [← sum_range_ite_sub hN fun q ↦ |(c q : ℝ) / σ - φ q|]
      refine sum_congr rfl fun q _ ↦ ?_
      by_cases hc : d ≤ q ∧ q - d < n
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
      · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, Int.cast_zero, zero_div, sub_zero,
          abs_zero]
    exact e.le.trans hε
  exact ⟨fun q ↦ if d ≤ q ∧ q - d < n then c (q - d) else 0, h1, h2, h3, h4⟩

/-- **An integer combination of two packed rows near two real rows.** Let `X` be near `φ` over
the scale `σ₁` and `Y` near `ψ` over the scale `σ₂`, on the same slots, and let `a`, `b` be
integers and `α`, `β` real numbers with `a σ₁ = α σ` and `b σ₂ = β σ` for a scale `σ ≠ 0`. Then
`a X - b Y` is the packed row of the integers `c = a c₁ - b c₂`, and

* the absolute values of the `c q` add up to at most `|a| cap₁ + |b| cap₂`;
* the absolute values of the `c q / σ` add up to at most `|α| cap₁ / |σ₁| + |β| cap₂ / |σ₂|`;
* the `c q / σ` are within `|α| ε₁ + |β| ε₂` of the row `α φ - β ψ` in the sum of absolute
  values.

The parities of the occupied slots of the two rows are not used, and nothing is said about the
parity of the combination. -/
theorem exists_mul_sub_mul {r₁ r₂ cap₁ cap₂ : ℕ} {σ₁ σ₂ ε₁ ε₂ : ℝ} {Y : ℤ} {ψ : ℕ → ℝ}
    (hX : PackedRowNear W n σ₁ r₁ cap₁ X φ ε₁) (hY : PackedRowNear W n σ₂ r₂ cap₂ Y ψ ε₂)
    (a b : ℤ) {α β : ℝ} (hσ : σ ≠ 0) (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (hα : (a : ℝ) * σ₁ = α * σ) (hβ : (b : ℝ) * σ₂ = β * σ) :
    ∃ c : ℕ → ℤ, a * X - b * Y = zPack W n c ∧
      ∑ q ∈ range n, |c q| ≤ |a| * cap₁ + |b| * cap₂ ∧
      ∑ q ∈ range n, |(c q : ℝ) / σ| ≤ |α| * (cap₁ / |σ₁|) + |β| * (cap₂ / |σ₂|) ∧
      ∑ q ∈ range n, |(c q : ℝ) / σ - (α * φ q - β * ψ q)| ≤ |α| * ε₁ + |β| * ε₂ := by
  obtain ⟨c₁, rfl, -, hc₁, hd₁⟩ := hX
  obtain ⟨c₂, rfl, -, hc₂, hd₂⟩ := hY
  have hpack : a * zPack W n c₁ - b * zPack W n c₂ =
      zPack W n fun q ↦ a * c₁ q - b * c₂ q := by
    rw [zPack_smul, zPack_smul, zPack_sub]
  -- the entries over the scale `σ`
  have hterm : ∀ q, ((a * c₁ q - b * c₂ q : ℤ) : ℝ) / σ =
      α * ((c₁ q : ℝ) / σ₁) - β * ((c₂ q : ℝ) / σ₂) := by
    intro q
    have e₁ : (a : ℝ) * c₁ q / σ = α * c₁ q / σ₁ := by
      rw [div_eq_div_iff hσ hσ₁]
      linear_combination (c₁ q : ℝ) * hα
    have e₂ : (b : ℝ) * c₂ q / σ = β * c₂ q / σ₂ := by
      rw [div_eq_div_iff hσ hσ₂]
      linear_combination (c₂ q : ℝ) * hβ
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, sub_div, e₁, e₂]
    ring
  have hc₁' : ∑ q ∈ range n, |(c₁ q : ℝ)| ≤ cap₁ := by exact_mod_cast hc₁
  have hc₂' : ∑ q ∈ range n, |(c₂ q : ℝ)| ≤ cap₂ := by exact_mod_cast hc₂
  have hcap : ∑ q ∈ range n, |a * c₁ q - b * c₂ q| ≤ |a| * cap₁ + |b| * cap₂ := by
    calc ∑ q ∈ range n, |a * c₁ q - b * c₂ q|
        ≤ ∑ q ∈ range n, (|a| * |c₁ q| + |b| * |c₂ q|) :=
          sum_le_sum fun q _ ↦ by
            rw [← abs_mul, ← abs_mul]
            exact abs_sub _ _
      _ = |a| * ∑ q ∈ range n, |c₁ q| + |b| * ∑ q ∈ range n, |c₂ q| := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ |a| * cap₁ + |b| * cap₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hc₁ (abs_nonneg a))
            (mul_le_mul_of_nonneg_left hc₂ (abs_nonneg b))
  have hsize : ∑ q ∈ range n, |((a * c₁ q - b * c₂ q : ℤ) : ℝ) / σ| ≤
      |α| * (cap₁ / |σ₁|) + |β| * (cap₂ / |σ₂|) := by
    calc ∑ q ∈ range n, |((a * c₁ q - b * c₂ q : ℤ) : ℝ) / σ|
        ≤ ∑ q ∈ range n, (|α| * (|(c₁ q : ℝ)| / |σ₁|) + |β| * (|(c₂ q : ℝ)| / |σ₂|)) :=
          sum_le_sum fun q _ ↦ by
            rw [hterm q, ← abs_div, ← abs_div, ← abs_mul, ← abs_mul]
            exact abs_sub _ _
      _ = |α| * ((∑ q ∈ range n, |(c₁ q : ℝ)|) / |σ₁|) +
            |β| * ((∑ q ∈ range n, |(c₂ q : ℝ)|) / |σ₂|) := by
          rw [sum_add_distrib, sum_div, sum_div, mul_sum, mul_sum]
      _ ≤ |α| * (cap₁ / |σ₁|) + |β| * (cap₂ / |σ₂|) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc₁' (abs_nonneg σ₁))
              (abs_nonneg α))
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc₂' (abs_nonneg σ₂))
              (abs_nonneg β))
  have hdist : ∑ q ∈ range n, |((a * c₁ q - b * c₂ q : ℤ) : ℝ) / σ - (α * φ q - β * ψ q)| ≤
      |α| * ε₁ + |β| * ε₂ := by
    calc ∑ q ∈ range n, |((a * c₁ q - b * c₂ q : ℤ) : ℝ) / σ - (α * φ q - β * ψ q)|
        ≤ ∑ q ∈ range n, (|α| * |(c₁ q : ℝ) / σ₁ - φ q| + |β| * |(c₂ q : ℝ) / σ₂ - ψ q|) :=
          sum_le_sum fun q _ ↦ by
            rw [hterm q, show α * ((c₁ q : ℝ) / σ₁) - β * ((c₂ q : ℝ) / σ₂) -
                (α * φ q - β * ψ q) =
              α * ((c₁ q : ℝ) / σ₁ - φ q) - β * ((c₂ q : ℝ) / σ₂ - ψ q) by ring,
              ← abs_mul, ← abs_mul]
            exact abs_sub _ _
      _ = |α| * ∑ q ∈ range n, |(c₁ q : ℝ) / σ₁ - φ q| +
            |β| * ∑ q ∈ range n, |(c₂ q : ℝ) / σ₂ - ψ q| := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ |α| * ε₁ + |β| * ε₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hd₁ (abs_nonneg α))
            (mul_le_mul_of_nonneg_left hd₂ (abs_nonneg β))
  exact ⟨fun q ↦ a * c₁ q - b * c₂ q, hpack, hcap, hsize, hdist⟩

/-- **The entries of a packed row near a real row, with their size over the scale.** For a
scale `σ > 0`, a row `X` near `φ` is the packed row of integers `c q` whose absolute values add
up to at most `cap`, whose sizes `|c q / σ|` add up to at most `cap / σ`, and which over `σ`
are within `ε` of `φ` in the sum of absolute values. The parity of the occupied slots is
dropped. The conclusion has the form of the conclusion of `exists_mul_sub_mul`, so that a user
takes rows of one kind and combinations of rows by one statement. -/
theorem exists_entries (h : PackedRowNear W n σ r cap X φ ε) (hσ : 0 < σ) :
    ∃ c : ℕ → ℤ, X = zPack W n c ∧ ∑ q ∈ range n, |c q| ≤ (cap : ℤ) ∧
      ∑ q ∈ range n, |(c q : ℝ) / σ| ≤ cap / σ ∧
      ∑ q ∈ range n, |(c q : ℝ) / σ - φ q| ≤ ε := by
  obtain ⟨c, hc, -, hcap, hε⟩ := h
  have hcap' : ∑ q ∈ range n, |(c q : ℝ)| ≤ cap := by exact_mod_cast hcap
  have hsize : ∑ q ∈ range n, |(c q : ℝ) / σ| = (∑ q ∈ range n, |(c q : ℝ)|) / σ := by
    rw [sum_div]
    exact sum_congr rfl fun q _ ↦ by rw [abs_div, abs_of_pos hσ]
  exact ⟨c, hc, hcap, hsize.le.trans (div_le_div_of_nonneg_right hcap' hσ.le), hε⟩

end PackedRowNear

/-! ### Horner steps by shifts, and digits of a narrower bias -/

/-- **Horner steps by shifts pack their digits.** The loop `acc ← acc · 2 ^ w + e g` for
`g = 0, …, n - 1`, from `0`, written with `Nat.shiftLeft` and `Nat.add`, ends with the packed
row of the `n` digits in the opposite order: the digit `e g` is at the slot `n - 1 - g`. The
digits may have any size. -/
theorem natRec_shiftLeft_add (w : ℕ) (e : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ ↦ ℕ) 0 (fun g acc ↦ Nat.add (Nat.shiftLeft acc w) (e g)) n =
      packSlots w n fun k ↦ e (n - 1 - k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : Nat.rec (motive := fun _ ↦ ℕ) 0
          (fun g acc ↦ Nat.add (Nat.shiftLeft acc w) (e g)) (n + 1) =
        Nat.rec (motive := fun _ ↦ ℕ) 0
          (fun g acc ↦ Nat.add (Nat.shiftLeft acc w) (e g)) n <<< w + e n := rfl
    have h0 : e (n + 1 - 1 - 0) = e n := by rw [show n + 1 - 1 - 0 = n by omega]
    have hfun : ∀ k < n, e (n + 1 - 1 - (k + 1)) = e (n - 1 - k) := fun k _ ↦ by
      rw [show n + 1 - 1 - (k + 1) = n - 1 - k by omega]
    rw [hstep, Nat.shiftLeft_eq, ih, packSlots_succ_low, h0, packSlots_congr hfun]
    exact Nat.add_comm _ _

/-- **Horner steps by shifts whose step `g` takes the digit `e (N - g)`.** The loop
`acc ← acc · 2 ^ w + e (N - g)` for `g = 0, …, n - 1`, from `0`, ends with the packed row of
the digits `e (N - (n - 1 - k))`; for `N = n - 1` the digit `e k` is at the slot `k`. It is
`natRec_shiftLeft_add` at the digits `g ↦ e (N - g)`, stated with `Nat.sub N g` in the step,
the form in which a kernel program writes a loop that runs down from the slot `N`. -/
theorem natRec_shiftLeft_add_sub (w : ℕ) (e : ℕ → ℕ) (N n : ℕ) :
    Nat.rec (motive := fun _ ↦ ℕ) 0
        (fun g acc ↦ Nat.add (Nat.shiftLeft acc w) (e (Nat.sub N g))) n =
      packSlots w n fun k ↦ e (N - (n - 1 - k)) :=
  natRec_shiftLeft_add w (fun g ↦ e (Nat.sub N g)) n

/-- **A slot of a wide biased row, moved to the bias of a narrower slot.** Let the entries
`c q`, `q < n`, fit slots of width `w`, and let `w ≤ W`. The slot `f < n` of the biased form of
the row of width `W` holds `c f + 2 ^ (W - 1)`; adding `2 ^ (w - 1)` and subtracting
`2 ^ (W - 1)` gives the natural number `c f + 2 ^ (w - 1)`, the digit of `c f` in a biased slot
of width `w`. -/
theorem slot_biased_add_sub_eq_toNat {W w n : ℕ} (hw : 0 < w) (hwW : w ≤ W) {c : ℕ → ℤ}
    (h : ZFits w n c) {f : ℕ} (hf : f < n) :
    slot W f (Int.toNat (Int.add (zPack W n c) (zBias W n))) + 2 ^ (w - 1) - 2 ^ (W - 1) =
      (c f + 2 ^ (w - 1)).toNat := by
  have hW : 0 < W := lt_of_lt_of_le hw hwW
  have hfit : ZFits W n c := zFits_of_le hwW h
  have h1 : ((c f + 2 ^ (W - 1)).toNat : ℤ) = c f + 2 ^ (W - 1) :=
    Int.toNat_of_nonneg (by linarith [(hfit f hf).1])
  have h2 : ((c f + 2 ^ (w - 1)).toNat : ℤ) = c f + 2 ^ (w - 1) :=
    Int.toNat_of_nonneg (by linarith [(h f hf).1])
  have key : (((c f + 2 ^ (W - 1)).toNat + 2 ^ (w - 1) : ℕ) : ℤ) =
      (((c f + 2 ^ (w - 1)).toNat + 2 ^ (W - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, h1, h2]
    ring
  rw [zPack_biased_toNat hW hfit, slot_packed_eq (toNat_slots_lt hW hfit) f, ite_eq_left hf]
  exact Nat.sub_eq_of_eq_add (Nat.cast_inj.mp key)

/-! ### A two-sided row from its half -/

/-- **The two-sided row of a half row.** For a half row `h` of the frequencies `0, …, K`: the
row on the window `K` with `h f` at the slot `K + f` and, at the slot `K - f`, the same number
(`sine = false`) or its negative (`sine = true`), for `1 ≤ f ≤ K`. The slot `K` holds `h 0`
for a cosine row and `0` for a sine row, and the slots past `2K` hold `0`. -/
def mirrorCoef (K : ℕ) (sine : Bool) (h : ℕ → ℤ) (x : ℕ) : ℤ :=
  if x < K then cond sine (-h (K - x)) (h (K - x))
  else if x = K then cond sine 0 (h 0)
  else if x ≤ 2 * K then h (x - K) else 0

variable {K : ℕ} {sine : Bool} {h : ℕ → ℤ} {x : ℕ}

/-- Below the middle slot the two-sided row holds `h (K - x)`, negated for a sine row. -/
theorem mirrorCoef_of_lt (sine : Bool) (h : ℕ → ℤ) (hx : x < K) :
    mirrorCoef K sine h x = cond sine (-h (K - x)) (h (K - x)) := by
  rw [mirrorCoef, ite_eq_left hx]

/-- The middle slot of the two-sided row holds `h 0` for a cosine row and `0` for a sine
row. -/
theorem mirrorCoef_self (K : ℕ) (sine : Bool) (h : ℕ → ℤ) :
    mirrorCoef K sine h K = cond sine 0 (h 0) := by
  rw [mirrorCoef, ite_eq_right (lt_irrefl K), ite_eq_left (rfl : K = K)]

/-- Above the middle slot, up to the slot `2K`, the two-sided row holds `h (x - K)`. -/
theorem mirrorCoef_of_gt (hx : K < x) (hx' : x ≤ 2 * K) :
    mirrorCoef K sine h x = h (x - K) := by
  rw [mirrorCoef, ite_eq_right (not_lt.mpr hx.le), ite_eq_right hx.ne', ite_eq_left hx']

/-- Past the slot `2K` the two-sided row vanishes. -/
theorem mirrorCoef_eq_zero (hx : 2 * K < x) : mirrorCoef K sine h x = 0 := by
  have h1 : ¬x < K := by omega
  have h2 : ¬x = K := by omega
  have h3 : ¬x ≤ 2 * K := by omega
  rw [mirrorCoef, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- **The two-sided row is exactly symmetric (cosine) or antisymmetric (sine) about its middle
slot**, for every half row: the slot `2K - x` holds the entry of the slot `x`, negated for a
sine row. -/
theorem mirrorCoef_reflect (K : ℕ) (sine : Bool) (h : ℕ → ℤ) {x : ℕ} (hx : x ≤ 2 * K) :
    mirrorCoef K sine h (2 * K - x) =
      cond sine (-mirrorCoef K sine h x) (mirrorCoef K sine h x) := by
  rcases Nat.lt_trichotomy x K with hlt | heq | hgt
  · have h1 : K < 2 * K - x := by omega
    have h2 : 2 * K - x ≤ 2 * K := Nat.sub_le _ _
    have h3 : 2 * K - x - K = K - x := by omega
    rw [mirrorCoef_of_gt h1 h2, mirrorCoef_of_lt sine h hlt, h3]
    cases sine
    · rw [Bool.cond_false, Bool.cond_false]
    · rw [Bool.cond_true, Bool.cond_true, neg_neg]
  · rw [heq, show 2 * K - K = K by omega, mirrorCoef_self]
    cases sine
    · rw [Bool.cond_false, Bool.cond_false]
    · rw [Bool.cond_true, Bool.cond_true, neg_zero]
  · have h1 : 2 * K - x < K := by omega
    have h3 : K - (2 * K - x) = x - K := by omega
    rw [mirrorCoef_of_lt sine h h1, mirrorCoef_of_gt hgt hx, h3]

/-- Half rows that agree at the frequencies `0, …, K` have the same two-sided row. -/
theorem mirrorCoef_congr {h' : ℕ → ℤ} (hh : ∀ f ≤ K, h f = h' f) (x : ℕ) :
    mirrorCoef K sine h x = mirrorCoef K sine h' x := by
  by_cases h1 : x < K
  · rw [mirrorCoef_of_lt sine h h1, mirrorCoef_of_lt sine h' h1, hh (K - x) (Nat.sub_le K x)]
  · by_cases h2 : x = K
    · rw [h2, mirrorCoef_self, mirrorCoef_self, hh 0 (Nat.zero_le K)]
    · by_cases h3 : x ≤ 2 * K
      · have h4 : K < x := by omega
        have h5 : x - K ≤ K := by omega
        rw [mirrorCoef_of_gt h4 h3, mirrorCoef_of_gt h4 h3, hh (x - K) h5]
      · have h4 : 2 * K < x := by omega
        rw [mirrorCoef_eq_zero h4, mirrorCoef_eq_zero h4]

/-- Every entry of the two-sided row is at most a bound of the entries `h f`, `f ≤ K`, of the
half row. -/
theorem abs_mirrorCoef_le {B : ℤ} (hB : ∀ f ≤ K, |h f| ≤ B) (x : ℕ) :
    |mirrorCoef K sine h x| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le K))
  by_cases h1 : x < K
  · rw [mirrorCoef_of_lt sine h h1]
    cases sine
    · rw [Bool.cond_false]
      exact hB _ (Nat.sub_le K x)
    · rw [Bool.cond_true, abs_neg]
      exact hB _ (Nat.sub_le K x)
  · by_cases h2 : x = K
    · rw [h2, mirrorCoef_self]
      cases sine
      · rw [Bool.cond_false]
        exact hB 0 (Nat.zero_le K)
      · rw [Bool.cond_true, abs_zero]
        exact hB0
    · by_cases h3 : x ≤ 2 * K
      · have h4 : K < x := by omega
        have h5 : x - K ≤ K := by omega
        rw [mirrorCoef_of_gt h4 h3]
        exact hB _ h5
      · have h4 : 2 * K < x := by omega
        rw [mirrorCoef_eq_zero h4, abs_zero]
        exact hB0

/-- **The size of the two-sided row.** The absolute values of the `2K + 1` entries of the
two-sided row add up to at most twice the sum of the absolute values of the entries
`h 0, …, h K` of the half row, for every half row and both kinds. -/
theorem sum_abs_mirrorCoef_le (K : ℕ) (sine : Bool) (h : ℕ → ℤ) :
    ∑ x ∈ range (2 * K + 1), |(mirrorCoef K sine h x : ℝ)| ≤
      2 * ∑ f ∈ range (K + 1), |(h f : ℝ)| := by
  have hsymm : ∀ x ≤ 2 * K, |(mirrorCoef K sine h (2 * K - x) : ℝ)| =
      |(mirrorCoef K sine h x : ℝ)| := by
    intro x hx
    have hr := mirrorCoef_reflect K sine h hx
    cases sine
    · rw [Bool.cond_false] at hr
      rw [hr]
    · rw [Bool.cond_true] at hr
      rw [hr, Int.cast_neg, abs_neg]
  have hupper : ∀ f ∈ range (K + 1), |(mirrorCoef K sine h (K + f) : ℝ)| ≤ |(h f : ℝ)| := by
    intro f hf
    have hf' := mem_range.mp hf
    rcases Nat.eq_zero_or_pos f with hf0 | hfpos
    · rw [hf0, Nat.add_zero, mirrorCoef_self]
      cases sine
      · exact le_of_eq (by rw [Bool.cond_false])
      · rw [Bool.cond_true, Int.cast_zero, abs_zero]
        exact abs_nonneg _
    · have h1 : K < K + f := by omega
      have h2 : K + f ≤ 2 * K := by omega
      exact le_of_eq (by rw [mirrorCoef_of_gt h1 h2, Nat.add_sub_cancel_left])
  calc ∑ x ∈ range (2 * K + 1), |(mirrorCoef K sine h x : ℝ)|
      ≤ 2 * ∑ f ∈ range (K + 1), |(mirrorCoef K sine h (K + f) : ℝ)| :=
        sum_range_le_two_mul_sum_add (F := fun x ↦ |(mirrorCoef K sine h x : ℝ)|) hsymm
          fun x ↦ abs_nonneg _
    _ ≤ 2 * ∑ f ∈ range (K + 1), |(h f : ℝ)| :=
        mul_le_mul_of_nonneg_left (sum_le_sum hupper) (by norm_num)

/-- The row of `K + 1` entries moved up by `K` slots, as a row of `2K + 1` slots. -/
theorem zUp_zPack_succ (W K : ℕ) (c : ℕ → ℤ) :
    zUp W K (zPack W (K + 1) c) = zPack W (2 * K + 1) fun q ↦ if K ≤ q then c (q - K) else 0 := by
  rw [zUp_zPack, show K + 1 + K = 2 * K + 1 by omega]

/-- **The two-sided sine row as an integer.** The row of the entries `c 0, …, c K` moved up by
`K` slots, less the row of the same entries in the opposite order, is the two-sided sine row
of `c` on the window `K`: `c f` at the slot `K + f`, `-c f` at the slot `K - f`, and `0` at
the slot `K`. No condition on the entries. -/
theorem zUp_zPack_sub_zPack_reverse (W K : ℕ) (c : ℕ → ℤ) :
    zUp W K (zPack W (K + 1) c) - zPack W (K + 1) (fun k ↦ c (K - k)) =
      zPack W (2 * K + 1) (mirrorCoef K true c) := by
  have h2 : zPack W (K + 1) (fun k ↦ c (K - k)) =
      zPack W (2 * K + 1) fun q ↦ if q < K + 1 then c (K - q) else 0 :=
    zPack_truncate (by omega) _
  have key : ∀ q < 2 * K + 1, (if K ≤ q then c (q - K) else 0) -
      (if q < K + 1 then c (K - q) else 0) = mirrorCoef K true c q := by
    intro q hq
    rcases Nat.lt_trichotomy q K with hlt | heq | hgt
    · have a1 : ¬K ≤ q := Nat.not_le.mpr hlt
      have a2 : q < K + 1 := by omega
      rw [ite_eq_right a1, ite_eq_left a2, mirrorCoef_of_lt true c hlt, Bool.cond_true, zero_sub]
    · have a1 : K ≤ K := le_rfl
      have a2 : K < K + 1 := Nat.lt_succ_self K
      rw [heq, ite_eq_left a1, ite_eq_left a2, mirrorCoef_self, Bool.cond_true, sub_self]
    · have a1 : K ≤ q := hgt.le
      have a2 : ¬q < K + 1 := by omega
      have a4 : q ≤ 2 * K := by omega
      rw [ite_eq_left a1, ite_eq_right a2, mirrorCoef_of_gt hgt a4, sub_zero]
  rw [zUp_zPack_succ, h2, zPack_sub]
  exact zPack_congr key

/-- **The two-sided cosine row as an integer.** The row of the entries `c 0, …, c K` moved up
by `K` slots, plus the row of the same entries in the opposite order, less `c 0` at the slot
`K`, is the two-sided cosine row of `c` on the window `K`: `c f` at the slots `K + f` and
`K - f`, with `c 0` once at the slot `K`. No condition on the entries. -/
theorem zUp_zPack_add_zPack_reverse_sub (W K : ℕ) (c : ℕ → ℤ) :
    zUp W K (zPack W (K + 1) c) + zPack W (K + 1) (fun k ↦ c (K - k)) - zUp W K (c 0) =
      zPack W (2 * K + 1) (mirrorCoef K false c) := by
  have h2 : zPack W (K + 1) (fun k ↦ c (K - k)) =
      zPack W (2 * K + 1) fun q ↦ if q < K + 1 then c (K - q) else 0 :=
    zPack_truncate (by omega) _
  have h3 : zUp W K (c 0) = zPack W (2 * K + 1)
      fun q ↦ if q < 1 + K then (if K ≤ q then c (q - K) else 0) else 0 := by
    have e : c 0 = zPack W 1 c := by rw [zPack, sum_range_one, Nat.mul_zero, pow_zero, mul_one]
    rw [e, zUp_zPack]
    exact zPack_truncate (by omega) _
  have key : ∀ q < 2 * K + 1, (if K ≤ q then c (q - K) else 0) +
      (if q < K + 1 then c (K - q) else 0) -
        (if q < 1 + K then (if K ≤ q then c (q - K) else 0) else 0) =
      mirrorCoef K false c q := by
    intro q hq
    rcases Nat.lt_trichotomy q K with hlt | heq | hgt
    · have a1 : ¬K ≤ q := Nat.not_le.mpr hlt
      have a2 : q < K + 1 := by omega
      have a3 : q < 1 + K := by omega
      rw [ite_eq_right a1, ite_eq_left a2, ite_eq_left a3, mirrorCoef_of_lt false c hlt,
        Bool.cond_false, zero_add, sub_zero]
    · have a1 : K ≤ K := le_rfl
      have a2 : K < K + 1 := Nat.lt_succ_self K
      have a3 : K < 1 + K := by omega
      rw [heq, ite_eq_left a1, ite_eq_left a2, ite_eq_left a3, Nat.sub_self, mirrorCoef_self,
        Bool.cond_false, add_sub_cancel_right]
    · have a1 : K ≤ q := hgt.le
      have a2 : ¬q < K + 1 := by omega
      have a3 : ¬q < 1 + K := by omega
      have a4 : q ≤ 2 * K := by omega
      rw [ite_eq_left a1, ite_eq_right a2, ite_eq_right a3, mirrorCoef_of_gt hgt a4, add_zero,
        sub_zero]
  rw [zUp_zPack_succ, h2, h3, zPack_add, zPack_sub]
  exact zPack_congr key

end CAS.Numerics
