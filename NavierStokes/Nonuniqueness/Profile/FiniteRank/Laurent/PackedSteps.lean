/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.PackedWindows
public import CAS.Numerics.PackedSignedWindows
public import CAS.Numerics.PackedLinearAlgebra
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Exact steps on packed rows of signed integers

The rows of the Laurent interaction program are packed rows whose slots hold signed integers
with the bias `slotBias W` or with a small offset `c`. Three facts carry every step:

* a natural number whose integer value is `∑ₖ (cₖ + B) 2^(Wk)` with `0 ≤ cₖ + B < 2^W` has the
  slots `cₖ + B`;
* the product of two rows is the row of the convolution of their slots
  (`sum_mul_sum_pow_eq_conv`, with `rowConv`);
* shifting a row down by `r` bits and masking every slot to `W - r` bits shifts every slot
  (`slot_shiftRight_land_constSlots`): the floor `⌊s / 2^r⌋` of a signed slot `s` with a bias
  divisible by `2^r` (`shiftRight_add_offset`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open CAS.Numerics Finset

/-- The convolution `∑_{i+i'=k} a_i b_{i'}` of `a` on `n` indices and `b` on `m` indices. -/
def rowConv (n m : ℕ) (a b : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range n, if i ≤ k ∧ k - i < m then a i * b (k - i) else 0

/-- The product of two finite power sums is the power sum of the convolution. -/
theorem sum_mul_sum_pow_eq_conv (n m : ℕ) (a b : ℕ → ℤ) (Y : ℤ) :
    (∑ i ∈ range n, a i * Y ^ i) * (∑ j ∈ range m, b j * Y ^ j) =
      ∑ k ∈ range (n + m), rowConv n m a b k * Y ^ k := by
  have hR : ∑ k ∈ range (n + m), rowConv n m a b k * Y ^ k =
      ∑ i ∈ range n, ∑ k ∈ range (n + m),
        (if i ≤ k ∧ k - i < m then a i * b (k - i) else 0) * Y ^ k := by
    simp only [rowConv, sum_mul]
    exact sum_comm
  rw [hR, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_sum]
  have key : ∀ k ∈ range (n + m), (if i ≤ k ∧ k - i < m then a i * b (k - i) else 0) * Y ^ k =
      if i ≤ k ∧ k - i < m then a i * Y ^ i * (b (k - i) * Y ^ (k - i)) else 0 := by
    intro k _
    split_ifs with h
    · rw [show Y ^ k = Y ^ i * Y ^ (k - i) by rw [← pow_add, Nat.add_sub_cancel' h.1]]
      ring
    · simp
  rw [sum_congr rfl key, ← sum_filter]
  have hi' := mem_range.mp hi
  have himg : (range (n + m)).filter (fun k ↦ i ≤ k ∧ k - i < m) = (range m).image (i + ·) := by
    ext k
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨k - i, h2, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, by omega, by omega⟩
  rw [himg, sum_image (fun x _ y _ h ↦ by simpa using h)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_sub_cancel_left]

/-- Shifting down by `r` bits and keeping the low `W - r` bits of every slot shifts every slot. -/
theorem slot_shiftRight_land_constSlots {W n r : ℕ} (hr : r ≤ W) (x : ℕ) {k : ℕ} (hk : k < n) :
    slot W k (Nat.land (Nat.shiftRight x r) (constSlots W n (2 ^ (W - r) - 1))) =
      Nat.shiftRight (slot W k x) r := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · have : r = 0 := by omega
    subst this
    simp [slot_eq, Nat.mod_one]
  change slot W k ((x >>> r) &&& constSlots W n (2 ^ (W - r) - 1)) = slot W k x >>> r
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_slot, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, testBit_slot]
  rw [constSlots_eq hW]
  by_cases hi : i < W
  · have hlt : ∀ j < n, 2 ^ (W - r) - 1 < 2 ^ W := fun _ _ ↦
      lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmask : (packSlots W n fun _ ↦ 2 ^ (W - r) - 1).testBit (W * k + i) =
        decide (i < W - r) := by
      have h1 := testBit_slot W k (packSlots W n fun _ ↦ 2 ^ (W - r) - 1) i
      rw [slot_packed_eq hlt k] at h1
      simp only [hk, ↓reduceIte, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and] at h1
      exact h1.symm
    simp only [hi, decide_true, Bool.true_and, hmask]
    by_cases hir : i < W - r
    · have h2 : r + i < W := by omega
      simp only [hir, h2, decide_true, Bool.and_true, Bool.true_and]
      rw [show r + (W * k + i) = W * k + (r + i) by ring]
    · have h2 : ¬ (r + i < W) := by omega
      simp [hir, h2]
  · have h2 : ¬ (r + i < W) := by omega
    simp [hi, h2]

/-- The floor of a slot with a bias divisible by `2^r`: `(s + B) >>> r = ⌊s / 2^r⌋ + B / 2^r`. -/
theorem shiftRight_add_offset {B r : ℕ} (hB : 2 ^ r ∣ B) {x : ℕ} {s : ℤ} (hx : (x : ℤ) = s + B) :
    ((Nat.shiftRight x r : ℕ) : ℤ) = s / 2 ^ r + (B / 2 ^ r : ℕ) := by
  obtain ⟨b, rfl⟩ := hB
  change ((x >>> r : ℕ) : ℤ) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)]
  have hpos : (0 : ℤ) < 2 ^ r := by positivity
  have : (x : ℤ) / 2 ^ r = s / 2 ^ r + b := by
    rw [hx]
    push_cast
    rw [Int.add_mul_ediv_left _ _ hpos.ne']
  rw [← this]
  push_cast
  rfl

/-! ### Linearity of the convolution -/

/-- Finite integer row convolution is additive in its left input. -/
theorem rowConv_add_left (n m : ℕ) (a a' b : ℕ → ℤ) (k : ℕ) :
    rowConv n m (fun i ↦ a i + a' i) b k = rowConv n m a b k + rowConv n m a' b k := by
  unfold rowConv
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Finite integer row convolution is additive in its right input. -/
theorem rowConv_add_right (n m : ℕ) (a b b' : ℕ → ℤ) (k : ℕ) :
    rowConv n m a (fun i ↦ b i + b' i) k = rowConv n m a b k + rowConv n m a b' k := by
  unfold rowConv
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- An integer scalar in the left input factors out of finite row convolution. -/
theorem rowConv_smul_left (n m : ℕ) (c : ℤ) (a b : ℕ → ℤ) (k : ℕ) :
    rowConv n m (fun i ↦ c * a i) b k = c * rowConv n m a b k := by
  unfold rowConv
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- An integer scalar in the right input factors out of finite row convolution. -/
theorem rowConv_smul_right (n m : ℕ) (c : ℤ) (a b : ℕ → ℤ) (k : ℕ) :
    rowConv n m a (fun i ↦ c * b i) k = c * rowConv n m a b k := by
  unfold rowConv
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Finite row convolution commutes with a finite sum in its left input. -/
theorem rowConv_sum_left {ι : Type*} (s : Finset ι) (n m : ℕ) (a : ι → ℕ → ℤ) (b : ℕ → ℤ)
    (k : ℕ) : rowConv n m (fun i ↦ ∑ x ∈ s, a x i) b k = ∑ x ∈ s, rowConv n m (a x) b k := by
  unfold rowConv
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [sum_mul]
  · simp

/-- Convolution of two integer rows of the same length is commutative. -/
theorem rowConv_comm (n : ℕ) (a b : ℕ → ℤ) (k : ℕ) : rowConv n n a b k = rowConv n n b a k := by
  unfold rowConv
  rw [← sum_filter, ← sum_filter]
  have himg : (range n).filter (fun i ↦ i ≤ k ∧ k - i < n) =
      ((range n).filter (fun i ↦ i ≤ k ∧ k - i < n)).image (fun i ↦ k - i) := by
    ext i
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨k - i, ⟨h3, by omega, by omega⟩, by omega⟩
    · rintro ⟨j, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h3, by omega, by omega⟩
  conv_lhs => rw [himg]
  rw [sum_image (fun x hx y hy h ↦ by
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy; omega)]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [mem_filter, mem_range] at hi
  rw [show k - (k - i) = i by omega, mul_comm]

/-! ### Shifted power sums -/

/-- A power sum shifted by `d`: `∑_{k<n} a_k Y^(k+d) = ∑_{k<n+d} [d ≤ k] a_{k-d} Y^k`. -/
theorem sum_mul_pow_add (n d : ℕ) (a : ℕ → ℤ) (Y : ℤ) :
    ∑ k ∈ range n, a k * Y ^ (k + d) =
      ∑ k ∈ range (n + d), (if d ≤ k then a (k - d) else 0) * Y ^ k := by
  rw [show n + d = d + n by ring, sum_range_add]
  have h0 : ∑ k ∈ range d, (if d ≤ k then a (k - d) else 0) * Y ^ k = 0 :=
    sum_eq_zero fun k hk ↦ by
      have : ¬ d ≤ k := by have := mem_range.mp hk; omega
      simp [this]
  rw [h0, zero_add]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [add_comm k d]

/-- A single power as a sum with an indicator. -/
theorem pow_eq_sum_ite {n j : ℕ} (hj : j < n) (c Y : ℤ) :
    c * Y ^ j = ∑ k ∈ range n, (if k = j then c else 0) * Y ^ k := by
  rw [sum_eq_single j (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (mem_range.mpr hj) h)]
  simp

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
