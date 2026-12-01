/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.ProgramSpec
import CAS.Numerics.FactorRowError

/-!
# The Gram rows and the pairings of the Laurent interaction program

With cosine parts bounded by the offset `c` (a guard of the row check), the Gram row of two
cosine parts holds the Gram values `∑ⱼ (φⱼᵥ * φⱼᵥ')ₖ` (`cast_gramW`, `gramVal`); spread to the
width `Wp` at the offset `cG`, multiplied by `2 cos θ` and moved to the window `Tp`, the rows give
the pairings as exact moment forms (`pairing_eq_of_rows`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open CAS.Numerics Finset

namespace LaurentKernel

variable {K : LaurentKernel} {Dmax Lmax : ℕ}

/-! ### The Gram rows -/

/-- The Gram value `∑ⱼ (φⱼᵥ * φⱼᵥ')_k` of two cosine parts. -/
def gramVal (a v v' k : ℕ) : ℤ :=
  ∑ j ∈ range K.F, rowConv K.q K.q (K.cosPartVal a v j) (K.cosPartVal a v' j) k

/-- A repeated-slot natural number casts to its base-`2^W` polynomial with constant digit `c`. -/
theorem cast_constSlots {W n c : ℕ} (hW : 0 < W) :
    (constSlots W n c : ℤ) = ∑ k ∈ range n, (c : ℤ) * (2 ^ W) ^ k := by
  rw [constSlots_eq hW, packSlots_eq_sum]
  push_cast
  exact sum_congr rfl fun k _ ↦ by rw [pow_mul]

/-- A row at the bias `slotBias W` moved to the offset `c`. -/
theorem cast_toOffset (hK : K.Valid Dmax Lmax) {x : ℕ} (hx : x < 2 ^ (K.W * K.q))
    (hb : ∀ k < K.q, |signedSlot K.W k x| ≤ K.c) (hc : K.c ≤ slotBias K.W) :
    (K.toOffset x : ℤ) = ∑ k ∈ range K.q, (signedSlot K.W k x + K.c) * (2 ^ K.W) ^ k := by
  have hx' := cast_eq_sum_signedSlot hx
  have hC := cast_constSlots (n := K.q) (c := slotBias K.W - K.c) hK.hW
  have hdiff : (x : ℤ) - (constSlots K.W K.q (slotBias K.W - K.c) : ℕ) =
      ∑ k ∈ range K.q, (signedSlot K.W k x + K.c) * (2 ^ K.W) ^ k := by
    rw [hx', hC, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [pow_mul, Nat.cast_sub hc]
    ring
  have hnn : 0 ≤ ∑ k ∈ range K.q, (signedSlot K.W k x + K.c) * (2 ^ K.W) ^ k :=
    sum_nonneg fun k hk ↦ mul_nonneg (by have := abs_le.mp (hb k (mem_range.mp hk)); linarith)
      (by positivity)
  unfold toOffset
  rw [Nat.sub_eq, Nat.cast_sub (by
    have : ((constSlots K.W K.q (slotBias K.W - K.c) : ℕ) : ℤ) ≤ (x : ℤ) := by linarith
    exact_mod_cast this)]
  exact hdiff

/-- **The Gram rows.** With cosine parts bounded by `c`, the Gram row holds the Gram values at the
bias `slotBias W`. -/
theorem cast_gramW (hK : K.Valid Dmax Lmax) (a v v' : ℕ) (hc : K.c ≤ slotBias K.W)
    (hφ : ∀ j < K.F, ∀ i < K.q, |K.cosPartVal a v j i| ≤ K.c)
    (hψ : ∀ j < K.F, ∀ i < K.q, |K.cosPartVal a v' j i| ≤ K.c)
    (hG : ∀ k < K.qG, |K.gramVal a v v' k| ≤ slotBias K.W) :
    (K.gramW a v v' : ℤ) =
      ∑ k ∈ range K.qG, (K.gramVal a v v' k + slotBias K.W) * (2 ^ K.W) ^ k := by
  set Y : ℤ := 2 ^ K.W
  set c : ℤ := (K.c : ℤ)
  have hq : K.qG = K.q + K.q - 1 := by unfold qG q; omega
  have hq1 : K.q + K.q = K.qG + 1 := by unfold qG q; omega
  -- the integer values of the rows at the offset `c`
  have hX : ∀ w, (∀ j < K.F, ∀ i < K.q, |K.cosPartVal a w j i| ≤ K.c) → ∀ j < K.F,
      (K.toOffset (K.cosPart a w j) : ℤ) =
        ∑ i ∈ range K.q, (K.cosPartVal a w j i + c) * Y ^ i := by
    intro w hw j hj
    rw [cast_toOffset hK (cosPart_lt hK a w j) (fun k hk ↦ by
      rw [signedSlot_cosPart hK a w hj hk]; exact hw j hj k hk) hc]
    exact sum_congr rfl fun i hi ↦ by rw [signedSlot_cosPart hK a w hj (mem_range.mp hi)]
  have hones : (K.ones : ℤ) = ∑ i ∈ range K.q, (1 : ℤ) * Y ^ i := by
    unfold ones; rw [cast_constSlots hK.hW]; push_cast; rfl
  have hB : (constSlots K.W K.qG (slotBias K.W) : ℤ) =
      ∑ k ∈ range K.qG, (slotBias K.W : ℤ) * Y ^ k :=
    cast_constSlots hK.hW
  -- the convolution over `q + q` indices: the last coefficient vanishes
  have hlast : ∀ f g : ℕ → ℤ, rowConv K.q K.q f g K.qG = 0 := by
    intro f g
    unfold rowConv
    refine sum_eq_zero fun i hi ↦ ?_
    have := mem_range.mp hi
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (by omega))]
  have hconv : ∀ f g : ℕ → ℤ, (∑ i ∈ range K.q, f i * Y ^ i) * (∑ i ∈ range K.q, g i * Y ^ i) =
      ∑ k ∈ range K.qG, rowConv K.q K.q f g k * Y ^ k := by
    intro f g
    rw [sum_mul_sum_pow_eq_conv, hq1, sum_range_succ, hlast, zero_mul, add_zero]
  -- the minuend and the subtrahend
  set A := Nat.add (Nat.add (natSum K.F fun j ↦ Nat.mul (K.toOffset (K.cosPart a v j))
      (K.toOffset (K.cosPart a v' j)))
      (Nat.mul (Nat.mul K.F (Nat.mul K.c K.c)) (Nat.mul K.ones K.ones)))
      (constSlots K.W K.qG (slotBias K.W)) with hA
  set Bs := Nat.mul K.c (Nat.mul (Nat.add (natSum K.F fun j ↦ K.toOffset (K.cosPart a v j))
      (natSum K.F fun j ↦ K.toOffset (K.cosPart a v' j))) K.ones) with hBs
  have h1 : ((natSum K.F fun j ↦ Nat.mul (K.toOffset (K.cosPart a v j))
      (K.toOffset (K.cosPart a v' j)) : ℕ) : ℤ) = ∑ k ∈ range K.qG, (∑ j ∈ range K.F,
      rowConv K.q K.q (fun i ↦ K.cosPartVal a v j i + c) (fun i ↦ K.cosPartVal a v' j i + c) k) *
        Y ^ k := by
    rw [natSum_eq_sum, Nat.cast_sum]
    rw [sum_congr rfl fun j hj ↦ by
      rw [Nat.mul_eq, Nat.cast_mul, hX v hφ j (mem_range.mp hj), hX v' hψ j (mem_range.mp hj),
        hconv]]
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ by rw [sum_mul]
  have h2 : ((Nat.mul (Nat.mul K.F (Nat.mul K.c K.c)) (Nat.mul K.ones K.ones) : ℕ) : ℤ) =
      ∑ k ∈ range K.qG, (K.F * (c * c) * rowConv K.q K.q (fun _ ↦ 1) (fun _ ↦ 1) k) * Y ^ k := by
    simp only [Nat.mul_eq]
    push_cast
    rw [hones, hconv, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  have hS : ∀ w, (∀ j < K.F, ∀ i < K.q, |K.cosPartVal a w j i| ≤ K.c) →
      ((natSum K.F fun j ↦ K.toOffset (K.cosPart a w j) : ℕ) : ℤ) =
        ∑ i ∈ range K.q, (∑ j ∈ range K.F, (K.cosPartVal a w j i + c)) * Y ^ i := by
    intro w hw
    rw [natSum_eq_sum, Nat.cast_sum, sum_congr rfl fun j hj ↦ hX w hw j (mem_range.mp hj),
      sum_comm]
    exact sum_congr rfl fun i _ ↦ by rw [sum_mul]
  have hAval : (A : ℤ) = ∑ k ∈ range K.qG, ((∑ j ∈ range K.F,
      rowConv K.q K.q (fun i ↦ K.cosPartVal a v j i + c) (fun i ↦ K.cosPartVal a v' j i + c) k) +
      K.F * (c * c) * rowConv K.q K.q (fun _ ↦ 1) (fun _ ↦ 1) k + slotBias K.W) * Y ^ k := by
    rw [hA]
    simp only [Nat.add_eq]
    push_cast
    rw [h1, h2, hB, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have hBval : (Bs : ℤ) = ∑ k ∈ range K.qG, (c * rowConv K.q K.q
      (fun i ↦ ∑ j ∈ range K.F, (K.cosPartVal a v j i + c) +
        ∑ j ∈ range K.F, (K.cosPartVal a v' j i + c)) (fun _ ↦ 1) k) * Y ^ k := by
    rw [hBs]
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    rw [hS v hφ, hS v' hψ, ← sum_add_distrib, hones]
    rw [sum_congr rfl fun i _ ↦ (add_mul _ _ _).symm, hconv, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  -- the coefficientwise identity
  have hcoef : ∀ k, (∑ j ∈ range K.F,
      rowConv K.q K.q (fun i ↦ K.cosPartVal a v j i + c) (fun i ↦ K.cosPartVal a v' j i + c) k) +
      K.F * (c * c) * rowConv K.q K.q (fun _ ↦ 1) (fun _ ↦ 1) k + slotBias K.W -
      c * rowConv K.q K.q (fun i ↦ ∑ j ∈ range K.F, (K.cosPartVal a v j i + c) +
        ∑ j ∈ range K.F, (K.cosPartVal a v' j i + c)) (fun _ ↦ 1) k =
      K.gramVal a v v' k + slotBias K.W := by
    intro k
    have e1 : ∀ j, rowConv K.q K.q (fun i ↦ K.cosPartVal a v j i + c)
        (fun i ↦ K.cosPartVal a v' j i + c) k =
        rowConv K.q K.q (K.cosPartVal a v j) (K.cosPartVal a v' j) k +
        c * rowConv K.q K.q (K.cosPartVal a v j) (fun _ ↦ 1) k +
        c * rowConv K.q K.q (K.cosPartVal a v' j) (fun _ ↦ 1) k +
        c * c * rowConv K.q K.q (fun _ ↦ 1) (fun _ ↦ 1) k := by
      intro j
      have hA1 : (fun i ↦ K.cosPartVal a v j i + c) =
          fun i ↦ K.cosPartVal a v j i + c * (fun _ ↦ (1 : ℤ)) i := by funext i; ring
      have hA2 : (fun i ↦ K.cosPartVal a v' j i + c) =
          fun i ↦ K.cosPartVal a v' j i + c * (fun _ ↦ (1 : ℤ)) i := by funext i; ring
      rw [hA1, hA2, rowConv_add_left, rowConv_add_right, rowConv_add_right, rowConv_smul_left,
        rowConv_smul_right, rowConv_smul_left, rowConv_smul_right,
        rowConv_comm K.q (fun _ ↦ 1) (K.cosPartVal a v' j)]
      ring
    have e2 : rowConv K.q K.q (fun i ↦ ∑ j ∈ range K.F, (K.cosPartVal a v j i + c) +
        ∑ j ∈ range K.F, (K.cosPartVal a v' j i + c)) (fun _ ↦ 1) k =
        ∑ j ∈ range K.F, rowConv K.q K.q (K.cosPartVal a v j) (fun _ ↦ 1) k +
        ∑ j ∈ range K.F, rowConv K.q K.q (K.cosPartVal a v' j) (fun _ ↦ 1) k +
        2 * K.F * c * rowConv K.q K.q (fun _ ↦ 1) (fun _ ↦ 1) k := by
      have hf : (fun i ↦ ∑ j ∈ range K.F, (K.cosPartVal a v j i + c) +
          ∑ j ∈ range K.F, (K.cosPartVal a v' j i + c)) = fun i ↦
          (∑ j ∈ range K.F, K.cosPartVal a v j i + ∑ j ∈ range K.F, K.cosPartVal a v' j i) +
            (2 * K.F * c) * (fun _ ↦ (1 : ℤ)) i := by
        funext i
        simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        ring
      rw [hf, rowConv_add_left, rowConv_smul_left]
      have hs : (fun i ↦ ∑ j ∈ range K.F, K.cosPartVal a v j i +
          ∑ j ∈ range K.F, K.cosPartVal a v' j i) = fun i ↦
          (fun i ↦ ∑ j ∈ range K.F, K.cosPartVal a v j i) i +
            (fun i ↦ ∑ j ∈ range K.F, K.cosPartVal a v' j i) i := rfl
      rw [hs, rowConv_add_left, rowConv_sum_left, rowConv_sum_left]
    unfold gramVal
    rw [sum_congr rfl fun j _ ↦ e1 j, e2]
    simp only [sum_add_distrib, ← mul_sum]
    rw [sum_const, card_range, nsmul_eq_mul]
    ring
  have hval : (A : ℤ) - (Bs : ℤ) =
      ∑ k ∈ range K.qG, (K.gramVal a v v' k + slotBias K.W) * Y ^ k := by
    rw [hAval, hBval, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by rw [← sub_mul, hcoef k]
  have hnn : 0 ≤ ∑ k ∈ range K.qG, (K.gramVal a v v' k + slotBias K.W) * Y ^ k :=
    sum_nonneg fun k hk ↦ mul_nonneg (by
      have := abs_le.mp (hG k (mem_range.mp hk)); linarith) (by positivity)
  unfold gramW
  rw [← hA, ← hBs, Nat.sub_eq, Nat.cast_sub (by
    have : (Bs : ℤ) ≤ (A : ℤ) := by linarith
    exact_mod_cast this), hval]

/-! ### Rows at the offset `cG` -/

/-- A packed row of `n` slots `f k` is the packed row of `m ≥ n` slots of `f` cut at `n`. -/
theorem packSlots_extend {W n m : ℕ} (h : n ≤ m) (f : ℕ → ℕ) :
    packSlots W n f = packSlots W m (fun k ↦ if k < n then f k else 0) := by
  simp only [packSlots_eq_sum]
  rw [← sum_range_add_sum_Ico _ h]
  have h0 : ∑ k ∈ Ico n m, (if k < n then f k else 0) * 2 ^ (W * k) = 0 :=
    sum_eq_zero fun k hk ↦ by
      have : ¬ k < n := by have := (mem_Ico.mp hk).1; omega
      simp [this]
  rw [h0, add_zero]
  exact sum_congr rfl fun k hk ↦ by simp [mem_range.mp hk]

/-- A natural number with the integer value `∑_{k<n} (gₖ + o) Y^k`, `0 ≤ gₖ + o < 2^W`, is that
packed row. -/
theorem eq_packSlots_of_cast {W n x o : ℕ} {g : ℕ → ℤ} (hg : ∀ k < n, 0 ≤ g k + o ∧ g k + o < 2 ^ W)
    (hx : (x : ℤ) = ∑ k ∈ range n, (g k + o) * (2 ^ W) ^ k) :
    x = packSlots W n (fun k ↦ (g k + o).toNat) := by
  have : (x : ℤ) = (packSlots W n (fun k ↦ (g k + o).toNat) : ℤ) := by
    rw [hx, packSlots_eq_sum]
    push_cast
    refine sum_congr rfl fun k hk ↦ ?_
    rw [Int.toNat_of_nonneg (hg k (mem_range.mp hk)).1, pow_mul]
  exact_mod_cast this

/-- Packing nonnegative offset integer coefficients agrees with their base-`2^W` polynomial after
casting to ℤ. -/
theorem cast_packSlots_offset {W n o : ℕ} {g : ℕ → ℤ} (hg : ∀ k < n, 0 ≤ g k + o) :
    (packSlots W n (fun k ↦ (g k + o).toNat) : ℤ) = ∑ k ∈ range n, (g k + o) * (2 ^ W) ^ k := by
  rw [packSlots_eq_sum]
  push_cast
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Int.toNat_of_nonneg (hg k (mem_range.mp hk)), pow_mul]

/-- The structural bounds of the Gram rows and of the pairings. -/
structure ValidG : Prop where
  /-- The working slot width W of the Laurent and Gram stages is positive. -/
  hW : 0 < K.W
  /-- The pairing width Wp is at least the working width W. -/
  hWp : K.W ≤ K.Wp
  /-- The Gram row has qG = 4*T + 1 coefficients and at most 2^11 slots. -/
  hqG : K.qG ≤ 2 ^ 11
  /-- The Gram-row offset cG is at most the signed-slot bias slotBias W. -/
  hcG : K.cG ≤ slotBias K.W
  /-- Twice the Gram-row offset cG is strictly below the working radix 2^W. -/
  hcGp : 2 * K.cG < 2 ^ K.W

/-- **The spread Gram rows** at the offset `cG`. -/
theorem gramRow_eq (hK : K.Valid Dmax Lmax) (hG' : K.ValidG) (a v v' : ℕ) (hc : K.c ≤ slotBias K.W)
    (hφ : ∀ j < K.F, ∀ i < K.q, |K.cosPartVal a v j i| ≤ K.c)
    (hψ : ∀ j < K.F, ∀ i < K.q, |K.cosPartVal a v' j i| ≤ K.c)
    (hG : ∀ k < K.qG, |K.gramVal a v v' k| ≤ K.cG) :
    K.gramRow a v v' = packSlots K.Wp K.qG (fun k ↦ (K.gramVal a v v' k + K.cG).toNat) := by
  have hGB : ∀ k < K.qG, |K.gramVal a v v' k| ≤ slotBias K.W := fun k hk ↦
    (hG k hk).trans (by exact_mod_cast hG'.hcG)
  have hW := cast_gramW hK a v v' hc hφ hψ hGB
  have hC := cast_constSlots (n := K.qG) (c := slotBias K.W - K.cG) hK.hW
  have hdiff : ((K.gramW a v v' : ℕ) : ℤ) -
      (constSlots K.W K.qG (slotBias K.W - K.cG) : ℕ) =
      ∑ k ∈ range K.qG, (K.gramVal a v v' k + K.cG) * (2 ^ K.W) ^ k := by
    rw [hW, hC, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_sub hG'.hcG]
    ring
  have hnn : ∀ k < K.qG, 0 ≤ K.gramVal a v v' k + K.cG ∧
      K.gramVal a v v' k + K.cG < 2 ^ K.W := by
    intro k hk
    have := abs_le.mp (hG k hk)
    have h2 : ((2 * K.cG : ℕ) : ℤ) < 2 ^ K.W := by exact_mod_cast hG'.hcGp
    push_cast at h2
    constructor <;> linarith
  have hsub : Nat.sub (K.gramW a v v') (constSlots K.W K.qG (slotBias K.W - K.cG)) =
      packSlots K.W K.qG (fun k ↦ (K.gramVal a v v' k + K.cG).toNat) := by
    refine eq_packSlots_of_cast hnn ?_
    rw [Nat.sub_eq, Nat.cast_sub (by
      have : ((constSlots K.W K.qG (slotBias K.W - K.cG) : ℕ) : ℤ) ≤ (K.gramW a v v' : ℤ) := by
        have := sum_nonneg fun k (hk : k ∈ range K.qG) ↦ mul_nonneg (hnn k (mem_range.mp hk)).1
          (by positivity : (0 : ℤ) ≤ (2 ^ K.W) ^ k)
        linarith
      exact_mod_cast this), hdiff]
  unfold gramRow
  rw [hsub, packSlots_extend hG'.hqG, spread_packSlots hG'.hWp (fun k ↦ by
      split_ifs with hk
      · have := hnn k hk
        have e : ((K.gramVal a v v' k + K.cG).toNat : ℤ) < 2 ^ K.W := by
          rw [Int.toNat_of_nonneg this.1]; exact this.2
        exact_mod_cast e
      · positivity), ← packSlots_extend hG'.hqG]

/-! ### Multiplication by `2 cos θ` and widening -/

/-- The coefficients of `2 cos θ` times a row of `n` coefficients: `gₖ + gₖ₋₂`. -/
def cosStep (n : ℕ) (g : ℕ → ℤ) (k : ℕ) : ℤ :=
  (if k < n then g k else 0) + (if 2 ≤ k ∧ k - 2 < n then g (k - 2) else 0)

/-- The coefficients moved `e` up: `g_{k-e}`. -/
def widenVal (n e : ℕ) (g : ℕ → ℤ) (k : ℕ) : ℤ := if e ≤ k ∧ k - e < n then g (k - e) else 0

set_option linter.unusedSimpArgs false in
/-- Under the stated offset and slot-fit bounds, the packed cosine multiplication represents exactly
one integer cosine step. -/
theorem cosMul_eq (hG' : K.ValidG) {n : ℕ} (hn : 2 ≤ n) {g : ℕ → ℤ}
    (hg : ∀ k < n, 0 ≤ g k + K.cG)
    (hs : ∀ k < n + 2, 0 ≤ cosStep n g k + K.cG ∧ cosStep n g k + K.cG < 2 ^ K.Wp) :
    K.cosMul n (packSlots K.Wp n (fun k ↦ (g k + K.cG).toNat)) =
      packSlots K.Wp (n + 2) (fun k ↦ (cosStep n g k + K.cG).toNat) := by
  have hWp : 0 < K.Wp := lt_of_lt_of_le hG'.hW hG'.hWp
  set x := packSlots K.Wp n (fun k ↦ (g k + K.cG).toNat)
  have hx : (x : ℤ) = ∑ k ∈ range n, (g k + K.cG) * ((2 : ℤ) ^ K.Wp) ^ k :=
    cast_packSlots_offset hg
  have hsh : ((Nat.shiftLeft x (2 * K.Wp) : ℕ) : ℤ) =
      ∑ k ∈ range (n + 2), (if 2 ≤ k ∧ k - 2 < n then g (k - 2) + K.cG else 0) *
        ((2 : ℤ) ^ K.Wp) ^ k := by
    rw [show Nat.shiftLeft x (2 * K.Wp) = x * 2 ^ (2 * K.Wp) from Nat.shiftLeft_eq _ _]
    push_cast
    rw [hx, sum_mul]
    rw [show ∑ k ∈ range n, (g k + K.cG) * ((2 : ℤ) ^ K.Wp) ^ k * 2 ^ (2 * K.Wp) =
      ∑ k ∈ range n, (g k + K.cG) * ((2 : ℤ) ^ K.Wp) ^ (k + 2) from sum_congr rfl fun k _ ↦ by
        have e : (2 : ℤ) ^ (2 * K.Wp) = ((2 : ℤ) ^ K.Wp) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [pow_add, e]; ring]
    rw [sum_mul_pow_add]
    refine sum_congr rfl fun k hk ↦ ?_
    have := mem_range.mp hk
    by_cases h2 : 2 ≤ k
    · simp [h2, show k - 2 < n by omega]
    · simp [h2]
  have hlo : ((constSlots K.Wp 2 K.cG : ℕ) : ℤ) =
      K.cG * ((2 : ℤ) ^ K.Wp) ^ 0 + K.cG * ((2 : ℤ) ^ K.Wp) ^ 1 := by
    rw [cast_constSlots hWp]; simp [sum_range_succ]
  have hhi : ((Nat.shiftLeft (constSlots K.Wp 2 K.cG) (K.Wp * n) : ℕ) : ℤ) =
      K.cG * ((2 : ℤ) ^ K.Wp) ^ n + K.cG * ((2 : ℤ) ^ K.Wp) ^ (n + 1) := by
    rw [show Nat.shiftLeft (constSlots K.Wp 2 K.cG) (K.Wp * n) =
      constSlots K.Wp 2 K.cG * 2 ^ (K.Wp * n) from Nat.shiftLeft_eq _ _]
    push_cast
    rw [hlo, show (2 : ℤ) ^ (K.Wp * n) = ((2 : ℤ) ^ K.Wp) ^ n by rw [pow_mul]]
    ring
  have hall : ((constSlots K.Wp (n + 2) K.cG : ℕ) : ℤ) =
      ∑ k ∈ range (n + 2), (K.cG : ℤ) * ((2 : ℤ) ^ K.Wp) ^ k :=
    cast_constSlots hWp
  have hxn : (x : ℤ) = ∑ k ∈ range (n + 2), (if k < n then g k + K.cG else 0) *
      ((2 : ℤ) ^ K.Wp) ^ k := by
    rw [hx, sum_range_add, sum_range_succ, sum_range_succ, sum_range_zero]
    simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero,
      show ¬ (n + 1 < n) by omega]
    exact sum_congr rfl fun k hk ↦ by simp [mem_range.mp hk]
  have htot : (x : ℤ) + ((Nat.shiftLeft x (2 * K.Wp) : ℕ) : ℤ) +
      (((constSlots K.Wp 2 K.cG : ℕ) : ℤ) +
        ((Nat.shiftLeft (constSlots K.Wp 2 K.cG) (K.Wp * n) : ℕ) : ℤ)) -
      ((constSlots K.Wp (n + 2) K.cG : ℕ) : ℤ) =
      ∑ k ∈ range (n + 2), (cosStep n g k + K.cG) * ((2 : ℤ) ^ K.Wp) ^ k := by
    rw [hxn, hsh, hlo, hhi, hall]
    rw [pow_eq_sum_ite (n := n + 2) (j := 0) (by omega),
      pow_eq_sum_ite (n := n + 2) (j := 1) (by omega),
      pow_eq_sum_ite (n := n + 2) (j := n) (by omega),
      pow_eq_sum_ite (n := n + 2) (j := n + 1) (by omega)]
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.mp hk
    unfold cosStep
    rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul, ← sub_mul]
    congr 1
    by_cases h0 : k = 0
    · subst h0
      simp [show (0 : ℕ) < n by omega, show (0 : ℕ) ≠ n by omega, show (0 : ℕ) ≠ n + 1 by omega,
        show n ≠ 0 by omega]
    by_cases h1 : k = 1
    · subst h1
      simp [show (1 : ℕ) < n by omega, show (1 : ℕ) ≠ n by omega, show (1 : ℕ) ≠ n + 1 by omega,
        show n ≠ 0 by omega, show n ≠ 1 by omega]
    by_cases hn0 : k = n
    · subst hn0
      simp [h0, h1, show 2 ≤ k by omega, show k - 2 < k by omega, show k ≠ k + 1 by omega]
    by_cases hn1 : k = n + 1
    · subst hn1
      simp [show ¬ (n + 1 = 0) by omega, show ¬ (n + 1 = 1) by omega,
        show 2 ≤ n + 1 by omega, show n + 1 - 2 < n by omega, show ¬ (n + 1 < n) by omega,
        show n + 1 ≠ n by omega, show 0 < n by omega, show n ≠ 0 by omega, add_comm]
    · have hkn : k < n := by omega
      simp [h0, h1, hn0, hn1, hkn, show 2 ≤ k by omega, show k - 2 < n by omega]
      ring
  refine eq_packSlots_of_cast hs ?_
  have hnn : 0 ≤ ∑ k ∈ range (n + 2), (cosStep n g k + K.cG) * ((2 : ℤ) ^ K.Wp) ^ k :=
    sum_nonneg fun k hk ↦ mul_nonneg (hs k (mem_range.mp hk)).1 (by positivity)
  unfold cosMul
  simp only [Nat.add_eq, Nat.sub_eq]
  rw [Nat.cast_sub (by
    have : ((constSlots K.Wp (n + 2) K.cG : ℕ) : ℤ) ≤
        (x : ℤ) + ((Nat.shiftLeft x (2 * K.Wp) : ℕ) : ℤ) +
        (((constSlots K.Wp 2 K.cG : ℕ) : ℤ) +
          ((Nat.shiftLeft (constSlots K.Wp 2 K.cG) (K.Wp * n) : ℕ) : ℤ)) := by linarith
    exact_mod_cast this)]
  push_cast
  linarith [htot]

/-- **Widening** a row at the offset `cG`. -/
theorem widen_eq (hG' : K.ValidG) {n e : ℕ} {g : ℕ → ℤ}
    (hg : ∀ k < n + 2 * e, 0 ≤ widenVal n e g k + K.cG ∧ widenVal n e g k + K.cG < 2 ^ K.Wp)
    (hg0 : ∀ k < n, 0 ≤ g k + K.cG) :
    K.widen n e (packSlots K.Wp n (fun k ↦ (g k + K.cG).toNat)) =
      packSlots K.Wp (n + 2 * e) (fun k ↦ (widenVal n e g k + K.cG).toNat) := by
  have hWp : 0 < K.Wp := lt_of_lt_of_le hG'.hW hG'.hWp
  refine eq_packSlots_of_cast hg ?_
  unfold widen
  simp only [Nat.add_eq]
  rw [show Nat.shiftLeft (packSlots K.Wp n fun k ↦ (g k + K.cG).toNat) (K.Wp * e) =
      (packSlots K.Wp n fun k ↦ (g k + K.cG).toNat) * 2 ^ (K.Wp * e) from Nat.shiftLeft_eq _ _,
    show Nat.shiftLeft (constSlots K.Wp e K.cG) (K.Wp * (n + e)) =
      constSlots K.Wp e K.cG * 2 ^ (K.Wp * (n + e)) from Nat.shiftLeft_eq _ _]
  push_cast
  rw [cast_packSlots_offset hg0, cast_constSlots hWp, sum_mul, sum_mul]
  rw [show (2 : ℤ) ^ (K.Wp * e) = ((2 : ℤ) ^ K.Wp) ^ e by rw [pow_mul],
    show (2 : ℤ) ^ (K.Wp * (n + e)) = ((2 : ℤ) ^ K.Wp) ^ (n + e) by rw [pow_mul]]
  simp only [mul_assoc, ← pow_add]
  rw [sum_mul_pow_add n e (fun k ↦ g k + K.cG), sum_mul_pow_add e (n + e) (fun _ ↦ (K.cG : ℤ))]
  -- every sum over the range `n + 2e`
  have e1 : ∑ k ∈ range (n + e), (if e ≤ k then g (k - e) + (K.cG : ℤ) else 0) *
      ((2 : ℤ) ^ K.Wp) ^ k = ∑ k ∈ range (n + 2 * e),
        (if e ≤ k ∧ k - e < n then g (k - e) + (K.cG : ℤ) else 0) * ((2 : ℤ) ^ K.Wp) ^ k := by
    rw [show n + 2 * e = (n + e) + e by ring]
    conv_rhs => rw [sum_range_add]
    have h0 : ∑ k ∈ range e, (if e ≤ n + e + k ∧ n + e + k - e < n then g (n + e + k - e) +
        (K.cG : ℤ) else 0) * ((2 : ℤ) ^ K.Wp) ^ (n + e + k) = 0 :=
      sum_eq_zero fun k _ ↦ by
        have : ¬ (e ≤ n + e + k ∧ n + e + k - e < n) := by omega
        simp [this]
    rw [h0, add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have := mem_range.mp hk
    by_cases h : e ≤ k
    · simp [h, show k - e < n by omega]
    · simp [h]
  have e2 : ∑ k ∈ range e, (K.cG : ℤ) * ((2 : ℤ) ^ K.Wp) ^ k = ∑ k ∈ range (n + 2 * e),
      (if k < e then (K.cG : ℤ) else 0) * ((2 : ℤ) ^ K.Wp) ^ k := by
    rw [show n + 2 * e = e + (n + e) by ring]
    conv_rhs => rw [sum_range_add]
    have h0 : ∑ k ∈ range (n + e), (if e + k < e then (K.cG : ℤ) else 0) *
        ((2 : ℤ) ^ K.Wp) ^ (e + k) = 0 :=
      sum_eq_zero fun k _ ↦ by simp
    rw [h0, add_zero]
    exact sum_congr rfl fun k hk ↦ by simp [mem_range.mp hk]
  have e3 : ∑ k ∈ range (e + (n + e)), (if n + e ≤ k then (K.cG : ℤ) else 0) *
      ((2 : ℤ) ^ K.Wp) ^ k = ∑ k ∈ range (n + 2 * e),
        (if n + e ≤ k then (K.cG : ℤ) else 0) * ((2 : ℤ) ^ K.Wp) ^ k := by
    rw [show e + (n + e) = n + 2 * e by ring]
  rw [e1, e2, e3, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  unfold widenVal
  rw [← add_mul, ← add_mul]
  congr 1
  by_cases h1 : e ≤ k ∧ k - e < n
  · simp [h1, show ¬ (k < e) by omega, show ¬ (n + e ≤ k) by omega]
  · by_cases h2 : k < e
    · simp [h1, h2, show ¬ (n + e ≤ k) by omega]
    · simp [h1, h2, show n + e ≤ k by omega]

/-- The coefficients of `(2 cos θ)^e` times a row of `n` coefficients. -/
def cosPowVal (n : ℕ) (g : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => g
  | e + 1 => cosStep (n + 2 * e) (cosPowVal n g e)

/-- When every intermediate offset coefficient fits, iterated packed cosine multiplication
represents the exact iterated integer cosine steps. -/
theorem cosPow_eq (hG' : K.ValidG) {g : ℕ → ℤ} (hqG : 2 ≤ K.qG) (e : ℕ)
    (hg : ∀ i ≤ e, ∀ k < K.qG + 2 * i,
      0 ≤ cosPowVal K.qG g i k + K.cG ∧ cosPowVal K.qG g i k + K.cG < 2 ^ K.Wp) :
    K.cosPow e (packSlots K.Wp K.qG (fun k ↦ (g k + K.cG).toNat)) =
      packSlots K.Wp (K.qG + 2 * e) (fun k ↦ (cosPowVal K.qG g e k + K.cG).toNat) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have ih' := ih (fun i hi k hk ↦ hg i (by omega) k hk)
    change K.cosMul (K.qG + 2 * e) (K.cosPow e _) = _
    rw [ih', cosMul_eq hG' (by omega) (fun k hk ↦ (hg e (by omega) k hk).1)
      (fun k hk ↦ hg (e + 1) le_rfl k (by omega))]
    rfl

/-! ### The pairings -/

variable (K) in
/-- The slot `r` of the moment row. -/
def momentVal (r : ℕ) : ℕ := slot K.Wp r K.moment

variable (K) in
/-- The applied row `u_v = c0 η_v - ∑ₛ n_{v + qp - 1 - s} ηₛ`. -/
def uVal (η : ℕ → ℤ) (v : ℕ) : ℤ :=
  K.c0 * η v - ∑ s ∈ range K.qp, (K.momentVal (v + (K.qp - 1) - s) : ℤ) * η s

/-- The bounds of the pairing stage. -/
structure ValidP (Nmax : ℕ) : Prop where
  /-- The slot width Wp of the pairing stage is positive. -/
  hWp : 0 < K.Wp
  /-- The Gram-row offset cG is positive. -/
  hcG : 0 < K.cG
  /-- The negated off-central moment word fits in 2*qp - 1 = 4*Tp + 1 slots of width Wp. -/
  moment_lt : K.moment < 2 ^ (K.Wp * (2 * K.qp - 1))
  /-- Every stored moment value at index r < 2*qp - 1 is bounded by Nmax. -/
  moment_bound : ∀ r < 2 * K.qp - 1, K.momentVal r ≤ Nmax
  /-- The moment-window bound (2*qp - 1)*Nmax*(2*cG) stays below the pairing radix 2^Wp. -/
  window_fit : (2 * K.qp - 1) * Nmax * (2 * K.cG) < 2 ^ K.Wp
  /-- The applied-row offset d covers cG*(c0 + qp*Nmax), including the central moment c0. -/
  applied_offset : (K.c0 + K.qp * Nmax) * K.cG ≤ K.d
  /-- The pairing-product bound qp*(2*cG)*(2*d) stays below one Wp-bit radix. -/
  gram_fit : K.qp * (2 * K.cG) * (2 * K.d) < 2 ^ K.Wp
  /-- The applied-row offset d is at least the Gram-row offset cG. -/
  hcd : K.cG ≤ K.d

/-- **The pairings.** For two rows at the offset `cG` with values bounded by `cG`, the program's
moment form is `∑ₜ ξₜ u_{qp-1-t}`. -/
theorem pairing_eq_of_rows {Nmax : ℕ} (hP : K.ValidP Nmax) {X Y : ℕ} {ξ η : ℕ → ℤ}
    (hX : X = packSlots K.Wp K.qp (fun t ↦ (ξ t + K.cG).toNat))
    (hY : Y = packSlots K.Wp K.qp (fun t ↦ (η t + K.cG).toNat))
    (hξ : ∀ t < K.qp, |ξ t| ≤ K.cG) (hη : ∀ t < K.qp, |η t| ≤ K.cG) :
    laurentGramValue K.Wp K.qp K.cG K.d X (laurentApply K.Wp K.qp K.c0 K.moment K.cst Y) =
      ∑ t ∈ range K.qp, ξ t * K.uVal η (K.qp - 1 - t) := by
  have hcG := hP.hcG
  have hd := hP.applied_offset
  have hfit := hP.gram_fit
  have hmom : K.moment = packSlots K.Wp (2 * K.qp - 1) K.momentVal :=
    (packSlots_slot hP.moment_lt).symm
  have hones : K.onesP = packSlots K.Wp K.qp (fun _ ↦ 1) := constSlots_eq hP.hWp _ _
  have hwin := laurentWindow_eq (W := K.Wp) (q := K.qp) (a := Nmax) (b := 1)
    (n := K.momentVal) (y := fun _ ↦ 1) (fun r hr ↦ hP.moment_bound r hr) (fun _ _ ↦ le_rfl)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hP.window_fit)
  have hcst : K.cst = packSlots K.Wp K.qp (fun v ↦ (K.d - K.c0 * K.cG) +
      K.cG * ∑ u ∈ range K.qp, K.momentVal (v + (K.qp - 1) - u)) := by
    unfold cst
    rw [hones, hmom, hwin, constSlots_eq hP.hWp, mul_packSlots, packSlots_add]
    simp only [mul_one]
  have hηn : ∀ u < K.qp, (η u).natAbs ≤ K.cG := fun u hu ↦ by
    have := hη u hu; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  have hξn : ∀ u < K.qp, (ξ u).natAbs ≤ K.cG := fun u hu ↦ by
    have := hξ u hu; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  have hy : ∀ u < K.qp, (η u + K.cG).toNat ≤ 2 * K.cG := fun u hu ↦ by
    have := hηn u hu; omega
  have hcast : ∀ u < K.qp, (((η u + K.cG).toNat : ℕ) : ℤ) = η u + K.cG := fun u hu ↦ by
    have := hηn u hu; omega
  have hu : ∀ v < K.qp, (K.uVal η v).natAbs ≤ (K.c0 + K.qp * Nmax) * K.cG := by
    intro v hv
    have h2 : (∑ s ∈ range K.qp, (K.momentVal (v + (K.qp - 1) - s) : ℤ) * η s).natAbs ≤
        K.qp * Nmax * K.cG :=
      natAbs_sum_mul_le (fun s _ ↦ by rw [Int.natAbs_natCast]; exact hP.moment_bound _ (by omega))
        hηn
    have h3 : (↑K.c0 * η v).natAbs ≤ K.c0 * K.cG := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (hηn v hv)
    unfold uVal
    calc _ ≤ (↑K.c0 * η v).natAbs + (∑ s ∈ range K.qp,
          (K.momentVal (v + (K.qp - 1) - s) : ℤ) * η s).natAbs := Int.natAbs_sub_le _ _
      _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add h3 h2
  have hmain : ∀ v < K.qp, ((K.c0 * (η v + K.cG).toNat + ((K.d - K.c0 * K.cG) +
      K.cG * ∑ u ∈ range K.qp, K.momentVal (v + (K.qp - 1) - u)) : ℕ) : ℤ) -
      ((∑ u ∈ range K.qp, K.momentVal (v + (K.qp - 1) - u) * (η u + K.cG).toNat : ℕ) : ℤ) =
      K.d + K.uVal η v := by
    intro v hv
    have hc0 : K.c0 * K.cG ≤ K.d := le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hd
    have hs : (∑ u ∈ range K.qp, ((K.momentVal (v + (K.qp - 1) - u) : ℕ) : ℤ) *
        (((η u + K.cG).toNat : ℕ) : ℤ)) = ∑ u ∈ range K.qp,
          ((K.momentVal (v + (K.qp - 1) - u) : ℕ) : ℤ) * (η u + K.cG) :=
      sum_congr rfl fun u hu ↦ by rw [hcast u (mem_range.mp hu)]
    push_cast [Nat.cast_sub hc0]
    rw [hcast v hv, hs]
    simp only [uVal, mul_add, sum_add_distrib, ← sum_mul]
    ring
  have hle : ∀ v < K.qp, ∑ u ∈ range K.qp, K.momentVal (v + (K.qp - 1) - u) *
      (η u + K.cG).toNat ≤ K.c0 * (η v + K.cG).toNat +
        ((K.d - K.c0 * K.cG) + K.cG * ∑ u ∈ range K.qp, K.momentVal (v + (K.qp - 1) - u)) := by
    intro v hv
    have h1 := hmain v hv
    have h2 := hu v hv
    omega
  have happ : laurentApply K.Wp K.qp K.c0 K.moment K.cst Y =
      packSlots K.Wp K.qp (fun v ↦ (K.d + K.uVal η v).toNat) := by
    rw [hY, hcst, hmom, laurentApply_eq (a := Nmax) (b := 2 * K.cG)
      (fun r hr ↦ hP.moment_bound r hr) hy hP.window_fit hle]
    refine packSlots_congr fun v hv ↦ ?_
    have h1 := hmain v hv
    have h2 := hle v hv
    omega
  have hud : ∀ v < K.qp, (K.uVal η v).natAbs ≤ K.d := fun v hv ↦ (hu v hv).trans hd
  have hcd : K.cG ≤ K.d := hP.hcd
  rw [happ, hX]
  refine laurentGramValue_eq (A := 2 * K.cG) (B := 2 * K.d) _ _
    (fun t ht ↦ by have := hξn t ht; omega)
    (fun v hv ↦ by have := hud v hv; omega) hfit
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hfit)
    (lt_of_le_of_lt (by
      have h1 := Nat.mul_le_mul_left (K.qp * (2 * K.d)) (show 1 ≤ 2 * K.cG by omega)
      have h2 : K.qp * (2 * K.d) * (2 * K.cG) = K.qp * (2 * K.cG) * (2 * K.d) := by ring
      omega) hfit)
    (fun t ht ↦ by have := hξn t ht; omega)
    (fun v hv ↦ by have := hud v hv; omega)

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
