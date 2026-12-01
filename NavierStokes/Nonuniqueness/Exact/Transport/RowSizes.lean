/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowCheckSpec

/-!
# The sizes of the rows of the forcing program

## Motivation

Every step of the forcing program on a packed row is exact only if the entries fit their slots
(`Exact/Transport/RowSpec.lean`, `RowCheckSpec.lean`: the hypotheses `hfit`, `hfit'`, `hsum`).
Which bounds of the cosine parts and of the words make the entries of the products and of the
rows of a transport fit?

## The idea

A rounded entry is at most `|x| / 2^s + 1` (`abs_zShift_mul_le`). An entry of the convolution of
two rows of `n` slots is at most `n A B` for entries below `A` and `B` (SymLean's
`abs_zConv_le`), so a rounded product is at most `p` with `p 2^s ≤ n A B + 2^s`. The rows of a
transport are sums of at most three terms with the words `ρa`, `ρb`, `cb`: for `|ρa|, |ρb| ≤ R`
and `|cb| ≤ C` every entry is at most `(8 R + 12 C) p`.

## Main results

All for all entries and all words (scope: all).

* `abs_zShift_mul_le`: the size of a rounded number.
* `abs_prodVal_mul_le`: the size of a rounded product of two rows.
* `abs_shiftRow_le`, `abs_cosVal_le`, `abs_sinSqVal_le`: shifts, `2 cos θ` and `4 sin² θ`.
* `abs_transportVal_le`: the size of the rows of a transport.
* `conv_fits_of_abs_le`, `sum_fits_of_abs_le`: the hypotheses `hfit` and `hsum` of
  `forcingRowZ_eq`, `forcingPair_spec` from these bounds.

## Relations

`zShift_eq`, `abs_zConv_le` (SymLean `CAS/Numerics/PackedSignedRows.lean`); the entries
`prodVal`, `transportVal` (`Exact/Transport/RowSpec.lean`).

## What stays open

The sizes of the moment-weighted rows and of the products of the pairing rows (hypotheses
`happly` of `forcingPair_spec` and `hfit` of `pairEntry_eq`) are not here: they need the bound
of the rounded forcing rows from the guard `gX` and the sum of the absolute values of the moment
row (`forcingMomentLit_sum_le`, `ExactCert/ForcingGram/MomentCheck.lean`), and are in
`Exact/Transport/RowSizesPairing.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball (shiftRow)

/-- **The size of a rounded number**: `|zShift s x| 2^s ≤ |x| + 2^s`, for every `s` and `x`. -/
theorem abs_zShift_mul_le (s : ℕ) (x : ℤ) : |zShift s x| * 2 ^ s ≤ |x| + 2 ^ s := by
  rw [zShift_eq]
  have hd : (0 : ℤ) < 2 ^ s := by positivity
  have hh0 : (0 : ℤ) ≤ 2 ^ (s - 1) := by positivity
  have hhd : (2 : ℤ) ^ (s - 1) ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 := Int.ediv_mul_le (x + 2 ^ (s - 1)) hd.ne'
  have h2 : x + 2 ^ (s - 1) < (x + 2 ^ (s - 1)) / 2 ^ s * 2 ^ s + 2 ^ s := by
    have h := Int.lt_ediv_add_one_mul_self (x + 2 ^ (s - 1)) hd
    rwa [add_mul, one_mul] at h
  have hx1 := le_abs_self x
  have hx2 := neg_abs_le x
  rcases le_or_gt 0 ((x + 2 ^ (s - 1)) / 2 ^ s) with hz | hz
  · rw [abs_of_nonneg hz]
    linarith
  · rw [abs_of_neg hz, neg_mul]
    linarith

/-- The product of two integers below `X` and `Y` in absolute value is below `X Y`. -/
theorem abs_mul_le_of_abs_le {x y X Y : ℤ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- **The size of a rounded product of two rows** of `n` slots with entries below `A` and `B`:
`|prodVal n s c d q| 2^s ≤ n A B + 2^s`. -/
theorem abs_prodVal_mul_le {n s : ℕ} {c d : ℕ → ℤ} {A B : ℤ} (hB : 0 ≤ B)
    (hc : ∀ i < n, |c i| ≤ A) (hd : ∀ j < n, |d j| ≤ B) (q : ℕ) :
    |prodVal n s c d q| * 2 ^ s ≤ n * (A * B) + 2 ^ s := by
  have h1 := abs_zShift_mul_le s (zConv n n c d q)
  have h2 := abs_zConv_le hB hc hd q
  rw [prodVal]
  linarith

/-- A row moved up keeps the bound of its entries. -/
theorem abs_shiftRow_le {c : ℕ → ℤ} {X : ℤ} (hX : 0 ≤ X) (hc : ∀ i, |c i| ≤ X) (k q : ℕ) :
    |shiftRow k c q| ≤ X := by
  unfold shiftRow
  split_ifs
  · exact hc _
  · rw [abs_zero]
    exact hX

/-- `2 cos θ` times a row at most doubles the bound of its entries. -/
theorem abs_cosVal_le {c : ℕ → ℤ} {X : ℤ} (hX : 0 ≤ X) (hc : ∀ i, |c i| ≤ X) (q : ℕ) :
    |cosVal c q| ≤ 2 * X := by
  obtain ⟨h1l, h1u⟩ := abs_le.mp (hc q)
  obtain ⟨h2l, h2u⟩ := abs_le.mp (abs_shiftRow_le hX hc 2 q)
  rw [cosVal, abs_le]
  constructor <;> linarith

/-- `4 sin² θ` times a row multiplies the bound of its entries by at most four. -/
theorem abs_sinSqVal_le {c : ℕ → ℤ} {X : ℤ} (hX : 0 ≤ X) (hc : ∀ i, |c i| ≤ X) (q : ℕ) :
    |sinSqVal c q| ≤ 4 * X := by
  obtain ⟨h1l, h1u⟩ := abs_le.mp (hc q)
  obtain ⟨h2l, h2u⟩ := abs_le.mp (abs_shiftRow_le hX hc 2 q)
  obtain ⟨h4l, h4u⟩ := abs_le.mp (abs_shiftRow_le hX hc 4 q)
  rw [sinSqVal, abs_le]
  constructor <;> linarith

/-- **The size of the rows of a transport**: `(8 R + 12 C) p` for words with `|ρa|, |ρb| ≤ R`,
`|cb| ≤ C` and rounded products of the parts below `p`. -/
theorem abs_transportVal_le {n s : ℕ} {ρa ρb cb : ℤ} {α β : ℕ → ℕ → ℤ} {R C p : ℤ}
    (hp : 0 ≤ p) (hρa : |ρa| ≤ R) (hρb : |ρb| ≤ R) (hcb : |cb| ≤ C)
    (hP : ∀ v w i, |prodVal n s (α v) (β w) i| ≤ p) (k q : ℕ) :
    |transportVal n s ρa ρb cb α β k q| ≤ (8 * R + 12 * C) * p := by
  -- the three kinds of terms
  have hu : ∀ v w, |shiftRow 2 (prodVal n s (α v) (β w)) q| ≤ p := fun v w ↦
    abs_shiftRow_le hp (hP v w) 2 q
  have h4 : ∀ (ρ : ℤ), |ρ| ≤ R → ∀ v w,
      |4 * ρ * shiftRow 2 (prodVal n s (α v) (β w)) q| ≤ 4 * R * p := fun ρ hρ v w ↦ by
    refine abs_mul_le_of_abs_le ?_ (hu v w)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
    linarith
  have hcos : ∀ v w, |2 * cb * shiftRow 1 (cosVal (prodVal n s (α v) (β w))) q| ≤
      2 * C * (2 * p) := fun v w ↦ by
    refine abs_mul_le_of_abs_le ?_
      (abs_shiftRow_le (by linarith) (fun i ↦ abs_cosVal_le hp (hP v w) i) 1 q)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    linarith
  rcases k with _ | _ | k
  · have hD : ∀ i, |prodVal n s (α 1) (β 6) i - prodVal n s (α 1) (β 1) i -
        prodVal n s (α 9) (β 9) i| ≤ 3 * p := fun i ↦ by
      obtain ⟨a1l, a1u⟩ := abs_le.mp (hP 1 6 i)
      obtain ⟨a2l, a2u⟩ := abs_le.mp (hP 1 1 i)
      obtain ⟨a3l, a3u⟩ := abs_le.mp (hP 9 9 i)
      rw [abs_le]
      constructor <;> linarith
    have hS : |cb * sinSqVal (fun i ↦ prodVal n s (α 1) (β 6) i - prodVal n s (α 1) (β 1) i -
        prodVal n s (α 9) (β 9) i) q| ≤ C * (4 * (3 * p)) :=
      abs_mul_le_of_abs_le hcb (abs_sinSqVal_le (by linarith) hD q)
    obtain ⟨b1l, b1u⟩ := abs_le.mp (h4 ρa hρa 0 3)
    obtain ⟨b2l, b2u⟩ := abs_le.mp (h4 ρb hρb 0 0)
    obtain ⟨b3l, b3u⟩ := abs_le.mp hS
    change |4 * ρa * shiftRow 2 (prodVal n s (α 0) (β 3)) q -
        4 * ρb * shiftRow 2 (prodVal n s (α 0) (β 0)) q +
        cb * sinSqVal (fun i ↦ prodVal n s (α 1) (β 6) i - prodVal n s (α 1) (β 1) i -
          prodVal n s (α 9) (β 9) i) q| ≤ (8 * R + 12 * C) * p
    rw [abs_le]
    constructor <;> linarith
  · have hD : ∀ i, |prodVal n s (α 1) (β 7) i + prodVal n s (α 1) (β 0) i| ≤ 2 * p := fun i ↦ by
      obtain ⟨a1l, a1u⟩ := abs_le.mp (hP 1 7 i)
      obtain ⟨a2l, a2u⟩ := abs_le.mp (hP 1 0 i)
      rw [abs_le]
      constructor <;> linarith
    have hS : |4 * cb * shiftRow 2 (fun i ↦ prodVal n s (α 1) (β 7) i +
        prodVal n s (α 1) (β 0) i) q| ≤ 4 * C * (2 * p) := by
      refine abs_mul_le_of_abs_le ?_ (abs_shiftRow_le (by linarith) hD 2 q)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
      linarith
    obtain ⟨b1l, b1u⟩ := abs_le.mp (h4 ρa hρa 0 4)
    obtain ⟨b2l, b2u⟩ := abs_le.mp (h4 ρb hρb 0 1)
    obtain ⟨b3l, b3u⟩ := abs_le.mp hS
    obtain ⟨b4l, b4u⟩ := abs_le.mp (hcos 9 9)
    change |4 * ρa * shiftRow 2 (prodVal n s (α 0) (β 4)) q -
        4 * ρb * shiftRow 2 (prodVal n s (α 0) (β 1)) q +
        4 * cb * shiftRow 2 (fun i ↦ prodVal n s (α 1) (β 7) i + prodVal n s (α 1) (β 0) i) q -
        2 * cb * shiftRow 1 (cosVal (prodVal n s (α 9) (β 9))) q| ≤ (8 * R + 12 * C) * p
    rw [abs_le]
    constructor <;> linarith
  · have hD : ∀ i, |prodVal n s (α 1) (β 8) i + prodVal n s (α 9) (β 0) i| ≤ 2 * p := fun i ↦ by
      obtain ⟨a1l, a1u⟩ := abs_le.mp (hP 1 8 i)
      obtain ⟨a2l, a2u⟩ := abs_le.mp (hP 9 0 i)
      rw [abs_le]
      constructor <;> linarith
    have hS : |4 * cb * shiftRow 2 (fun i ↦ prodVal n s (α 1) (β 8) i +
        prodVal n s (α 9) (β 0) i) q| ≤ 4 * C * (2 * p) := by
      refine abs_mul_le_of_abs_le ?_ (abs_shiftRow_le (by linarith) hD 2 q)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
      linarith
    obtain ⟨b1l, b1u⟩ := abs_le.mp (h4 ρa hρa 0 5)
    obtain ⟨b2l, b2u⟩ := abs_le.mp (h4 ρb hρb 0 9)
    obtain ⟨b3l, b3u⟩ := abs_le.mp hS
    obtain ⟨b4l, b4u⟩ := abs_le.mp (hcos 9 1)
    change |4 * ρa * shiftRow 2 (prodVal n s (α 0) (β 5)) q -
        4 * ρb * shiftRow 2 (prodVal n s (α 0) (β 9)) q +
        4 * cb * shiftRow 2 (fun i ↦ prodVal n s (α 1) (β 8) i + prodVal n s (α 9) (β 0) i) q +
        2 * cb * shiftRow 1 (cosVal (prodVal n s (α 9) (β 1))) q| ≤ (8 * R + 12 * C) * p
    rw [abs_le]
    constructor <;> linarith

/-- **The convolutions of two families of parts fit their slots**: the hypothesis `hfit` of
`forcingRowZ_eq`, for entries below `A` and `B` with `n A B + 2^(s-1) < 2^(W-1)`. -/
theorem conv_fits_of_abs_le {W n s : ℕ} {α β : ℕ → ℕ → ℤ} {A B : ℤ} (hB : 0 ≤ B)
    (hα : ∀ v, ∀ i < n, |α v i| ≤ A) (hβ : ∀ w, ∀ j < n, |β w j| ≤ B)
    (hsize : n * (A * B) + 2 ^ (s - 1) < 2 ^ (W - 1)) (v w : ℕ) :
    ∀ q < n + n, -2 ^ (W - 1) ≤ zConv n n (α v) (β w) q ∧
      zConv n n (α v) (β w) q + 2 ^ (s - 1) < 2 ^ (W - 1) := fun q _ ↦ by
  obtain ⟨hl, hu⟩ := abs_le.mp (abs_zConv_le hB (hα v) (hβ w) q)
  have h0 : (0 : ℤ) ≤ 2 ^ (s - 1) := by positivity
  constructor <;> linarith

/-- **The sums of the two transports fit their slots**: the hypothesis `hsum` of
`forcingRowZ_eq`, for rows of a transport below `Tmax` with `2 Tmax + 2^(s₂-1) < 2^(W-1)`. -/
theorem sum_fits_of_abs_le {W s₂ : ℕ} {x y Tmax : ℤ} (hx : |x| ≤ Tmax) (hy : |y| ≤ Tmax)
    (hsize : 2 * Tmax + 2 ^ (s₂ - 1) < 2 ^ (W - 1)) :
    -2 ^ (W - 1) ≤ x + y ∧ x + y + 2 ^ (s₂ - 1) < 2 ^ (W - 1) := by
  obtain ⟨h1l, h1u⟩ := abs_le.mp hx
  obtain ⟨h2l, h2u⟩ := abs_le.mp hy
  have h0 : (0 : ℤ) ≤ 2 ^ (s₂ - 1) := by positivity
  constructor <;> linarith

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
