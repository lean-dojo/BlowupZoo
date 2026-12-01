/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualProfileSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualKernelRows
public import NavierStokes.Nonuniqueness.Determinant.ResidualMoments
public import CAS.Numerics.PackedRowMaps
public import CAS.Numerics.PackedConvolution
public import CAS.Numerics.PackedSignedRows
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# The second half of the residual kernel as integer arithmetic

The series of the first half are spread to the product width `Wp` (`slot_spreadS`) and their low
slot dropped (`slot_profSAt`); a profile series shifted in a row of `n` coefficients has the bias
of width `W` in the empty slots (`slot_profXOf`).

The signed rows use `zPack` and `zConv`: their polynomial identities apply before bias insertion,
without sign or slot-width assumptions on the coefficients.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset

/-- A uniform magnitude bound on the integer values along a list bounds their weighted sum by the
absolute coefficient sum times that bound, including repeated entries. -/
theorem abs_list_sum_mul_le {α : Type*} (xs : List α) (c f : α → ℤ) {B : ℤ}
    (h : ∀ x ∈ xs, |f x| ≤ B) :
    |(xs.map fun x ↦ c x * f x).sum| ≤ ((xs.map fun x ↦ (c x).natAbs).sum : ℤ) * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    have hx := h x List.mem_cons_self
    have ih' := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    refine (abs_add_le _ _).trans (add_le_add ?_ ih')
    rw [abs_mul, Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

/-- **Rounded combinations brought down to an offset.** When every slot of a rounded
combination is within `c ≤ β` of its offset `β`, subtracting the constant row `β - c` leaves the
rounded values offset by `c`, in a row of `m` slots. -/
theorem slot_packedRoundComb_sub {W w m k β c : ℕ} (hw : 0 < w) (hk : 0 < k) (hkW : k ≤ W)
    {cs : List (ℕ × ℕ × ℕ)} (hx : ∀ c ∈ cs, c.2.2 < 2 ^ (W * m))
    (hy : ∀ c ∈ cs, ∀ l < m, slot W l c.2.2 < 2 ^ w)
    (hβ : (coefPosSum cs + coefNegSum cs) * 2 ^ (w - 1) ≤ β * 2 ^ k)
    (hfit : 2 ^ (k - 1) + β * 2 ^ k + (coefPosSum cs + coefNegSum cs) * 2 ^ w < 2 ^ W)
    (hcβ : c ≤ β)
    (hval : ∀ l < m, |(combValueN w (cs.map fun c ↦ (c.1, c.2.1, slot W l c.2.2)) +
      ((2 ^ (k - 1) : ℕ) : ℤ)) / ((2 ^ k : ℕ) : ℤ)| ≤ c) :
    packedRoundComb W w m k β cs - constSlots W m (β - c) < 2 ^ (W * m) ∧
      ∀ l < m, (slot W l (packedRoundComb W w m k β cs - constSlots W m (β - c)) : ℤ) =
        (combValueN w (cs.map fun c ↦ (c.1, c.2.1, slot W l c.2.2)) +
          ((2 ^ (k - 1) : ℕ) : ℤ)) / ((2 ^ k : ℕ) : ℤ) + c := by
  have hW : 0 < W := lt_of_lt_of_le hk hkW
  have hlt := ResidualKernel.packedRoundComb_lt W w m k β cs hW
  have hs := fun l (hl : l < m) ↦ slot_packedRoundComb hw hk hkW hx hy hβ hfit hl
  have hge : ∀ l < m, β - c ≤ slot W l (packedRoundComb W w m k β cs) := by
    intro l hl
    have h1 := hs l hl
    have h2 := abs_le.mp (hval l hl)
    have : ((β - c : ℕ) : ℤ) ≤ slot W l (packedRoundComb W w m k β cs) := by
      rw [h1, Nat.cast_sub hcβ]; linarith [h2.1]
    exact_mod_cast this
  rw [slot_sub_constSlots hW hlt hge]
  refine ⟨packSlots_lt fun l hl ↦ lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt _ _ _), fun l hl ↦ ?_⟩
  rw [slot_packed_eq (fun l _ ↦ lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt _ _ _)), ite_eq_left hl,
    Nat.cast_sub (hge l hl), hs l hl, Nat.cast_sub hcβ]
  ring

/-- **A rounded row brought down to an offset.** The single-term case of
`slot_packedRoundComb_sub`: slot `l` is `⌊(x_l + 2^(k-1)) / 2^k⌋ + c` for the signed slots `x_l`
of the row (bias `2^(w-1)`). -/
theorem slot_roundRow_sub {W w m k β c x : ℕ} (hw : 0 < w) (hk : 0 < k) (hkW : k ≤ W)
    (hx : x < 2 ^ (W * m)) (hy : ∀ l < m, slot W l x < 2 ^ w) (hβ : 2 ^ (w - 1) ≤ β * 2 ^ k)
    (hfit : 2 ^ (k - 1) + β * 2 ^ k + 2 ^ w < 2 ^ W) (hcβ : c ≤ β)
    (hval : ∀ l < m, |((slot W l x : ℤ) - ((2 ^ (w - 1) : ℕ) : ℤ) + ((2 ^ (k - 1) : ℕ) : ℤ)) /
      ((2 ^ k : ℕ) : ℤ)| ≤ c) :
    packedRoundComb W w m k β [(1, 0, x)] - constSlots W m (β - c) < 2 ^ (W * m) ∧
      ∀ l < m, (slot W l (packedRoundComb W w m k β [(1, 0, x)] - constSlots W m (β - c)) : ℤ) =
        ((slot W l x : ℤ) - ((2 ^ (w - 1) : ℕ) : ℤ) + ((2 ^ (k - 1) : ℕ) : ℤ)) /
          ((2 ^ k : ℕ) : ℤ) + c := by
  have hcv : ∀ l, combValueN w (([(1, 0, x)] : List (ℕ × ℕ × ℕ)).map
      fun c ↦ (c.1, c.2.1, slot W l c.2.2)) = (slot W l x : ℤ) - ((2 ^ (w - 1) : ℕ) : ℤ) := by
    intro l; simp [combValueN]
  have h := slot_packedRoundComb_sub (cs := [(1, 0, x)]) (c := c) hw hk hkW
    (fun c hc ↦ by rw [List.mem_singleton] at hc; subst hc; exact hx)
    (fun c hc l hl ↦ by rw [List.mem_singleton] at hc; subst hc; exact hy l hl)
    (by change (1 + 0) * 2 ^ (w - 1) ≤ β * 2 ^ k; simpa using hβ)
    (by change 2 ^ (k - 1) + β * 2 ^ k + (1 + 0) * 2 ^ w < 2 ^ W; simpa using hfit) hcβ
    (fun l hl ↦ by rw [hcv]; exact hval l hl)
  exact ⟨h.1, fun l hl ↦ by rw [h.2 l hl, hcv]⟩

/-! ### Packed rows as polynomials in `2^w` -/

/-- Casting a natural packed row to integers gives `zPack` of its coefficients, without a bias. -/
theorem cast_packSlots (w n : ℕ) (f : ℕ → ℕ) :
    (packSlots w n f : ℤ) = zPack w n fun k ↦ (f k : ℤ) := by
  rw [packSlots_eq_sum, zPack]; push_cast; rfl

/-- Convolution distributes over addition of the left coefficient row. -/
theorem zconv_add_left (n m : ℕ) (a a' b : ℕ → ℤ) (q : ℕ) :
    zConv n m (fun i ↦ a i + a' i) b q = zConv n m a b q + zConv n m a' b q := by
  simp only [zConv, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Convolution distributes over addition of the right coefficient row. -/
theorem zconv_add_right (n m : ℕ) (a b b' : ℕ → ℤ) (q : ℕ) :
    zConv n m a (fun j ↦ b j + b' j) q = zConv n m a b q + zConv n m a b' q := by
  simp only [zConv, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- A natural number whose value is that of a row of integers in `[0, 2^w)` has them as its
slots. -/
theorem slot_of_cast_eq_pval {w n N : ℕ} {t : ℕ → ℤ} (ht : ∀ k < n, 0 ≤ t k ∧ t k < 2 ^ w)
    (hN : (N : ℤ) = zPack w n t) : N < 2 ^ (w * n) ∧ ∀ k < n, (slot w k N : ℤ) = t k := by
  have hpack : N = packSlots w n fun k ↦ (t k).toNat := by
    have : (N : ℤ) = (packSlots w n fun k ↦ (t k).toNat : ℕ) := by
      rw [hN, cast_packSlots]
      exact sum_congr rfl fun k hk ↦ by
        simp only [Int.toNat_of_nonneg (ht k (mem_range.mp hk)).1]
    exact_mod_cast this
  have hlt : ∀ k < n, (t k).toNat < 2 ^ w := fun k hk ↦ by
    have h := ht k hk
    have : ((t k).toNat : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h.1]; push_cast; exact h.2
    exact_mod_cast this
  refine ⟨hpack ▸ packSlots_lt hlt, fun k hk ↦ ?_⟩
  rw [hpack, slot_packed_eq hlt, ite_eq_left hk, Int.toNat_of_nonneg (ht k hk).1]

/-- Extending a signed row by zero coefficients preserves its packed integer value. -/
theorem pval_extend (w : ℕ) {n N : ℕ} (h : n ≤ N) (f : ℕ → ℤ) :
    zPack w n f = zPack w N fun k ↦ if k < n then f k else 0 := by
  unfold zPack
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have h2 : ∑ k ∈ Ico n N, (if k < n then f k else 0) * 2 ^ (w * k) = 0 :=
    sum_eq_zero fun k hk ↦ by rw [ite_eq_right (by have := (mem_Ico.mp hk).1; omega), zero_mul]
  rw [h2, add_zero]
  exact sum_congr rfl fun k hk ↦ by dsimp only; rw [ite_eq_left (mem_range.mp hk)]

/-- Multiplication by `2^(w s)` inserts `s` zero coefficients at the low end of a signed row. -/
theorem pval_shift (w n s : ℕ) (f : ℕ → ℤ) :
    2 ^ (w * s) * zPack w n f = zPack w (n + s) fun k ↦ if s ≤ k then f (k - s) else 0 := by
  unfold zPack
  rw [show n + s = s + n by ring, sum_range_add, mul_sum]
  have h1 : ∑ k ∈ range s, (if s ≤ k then f (k - s) else 0) * 2 ^ (w * k) = 0 :=
    sum_eq_zero fun k hk ↦ by rw [ite_eq_right (by have := mem_range.mp hk; omega), zero_mul]
  rw [h1, zero_add]
  refine sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [ite_eq_left (by omega), show s + k - s = k by omega, Nat.mul_add, pow_add]
  ring

/-- A bounded natural row is the packed integer polynomial of its ordinary decoded slots. -/
theorem cast_of_slots {w n N : ℕ} (hN : N < 2 ^ (w * n)) {f : ℕ → ℤ}
    (hs : ∀ k < n, (slot w k N : ℤ) = f k) : (N : ℤ) = zPack w n f := by
  conv_lhs => rw [← packSlots_slot hN]
  rw [cast_packSlots]
  exact sum_congr rfl fun k hk ↦ by dsimp only; rw [hs k (mem_range.mp hk)]

/-- Packing signed coefficients commutes with summation over a finite list. -/
theorem list_sum_pval {α : Type*} (w n : ℕ) (L : List α) (f : α → ℕ → ℤ) :
    (L.map fun x ↦ zPack w n (f x)).sum = zPack w n fun q ↦ (L.map fun x ↦ f x q).sum := by
  induction L with
  | nil => simp [zPack]
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, zPack_add]

/-- Convolution commutes with a finite list sum of right coefficient rows. -/
theorem zconv_list_right {α : Type*} (n m : ℕ) (L : List α) (a : ℕ → ℤ) (b : α → ℕ → ℤ)
    (q : ℕ) : zConv n m a (fun j ↦ (L.map fun x ↦ b x j).sum) q =
      (L.map fun x ↦ zConv n m a (b x) q).sum := by
  induction L with
  | nil => simp [zConv]
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [zconv_add_right, ih]

/-- The offsets of a product of biased rows cancel against the products with constant rows. -/
theorem zconv_biased (n m : ℕ) (x y : ℕ → ℤ) (c d : ℤ) (q : ℕ) :
    zConv n m (fun i ↦ x i + c) (fun j ↦ y j + d) q -
        d * zConv n m (fun i ↦ x i + c) (fun _ ↦ 1) q -
      c * zConv n m (fun _ ↦ 1) (fun j ↦ y j + d) q +
        c * d * zConv n m (fun _ ↦ 1) (fun _ ↦ 1) q =
    zConv n m x y q := by
  simp only [zConv, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Nonnegative coefficients give a nonnegative signed packed integer. -/
theorem pval_nonneg {w n : ℕ} {f : ℕ → ℤ} (h : ∀ k < n, 0 ≤ f k) : 0 ≤ zPack w n f :=
  sum_nonneg fun k hk ↦ mul_nonneg (h k (mem_range.mp hk)) (by positivity)

/-- The recursive packed-row sum is the ordinary natural list sum, allowing its polynomial
interpretation without changing row order or multiplicity. -/
theorem listRowSum_eq_sum (xs : List ℕ) : listRowSum xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change x + listRowSum xs = _; rw [ih, List.sum_cons]

/-- Convolution commutes with a finite list sum of left coefficient rows. -/
theorem zconv_list_left {α : Type*} (n m : ℕ) (L : List α) (a : α → ℕ → ℤ) (b : ℕ → ℤ)
    (q : ℕ) : zConv n m (fun i ↦ (L.map fun x ↦ a x i).sum) b q =
      (L.map fun x ↦ zConv n m (a x) b q).sum := by
  induction L with
  | nil => simp [zConv]
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [zconv_add_left, ih]

/-- Nonnegative entry bounds `A` and `B` bound every convolution coefficient by `n A B`. -/
theorem abs_zconv_le {n m : ℕ} {x y : ℕ → ℤ} {A B : ℤ} (hx : ∀ i < n, |x i| ≤ A)
    (hy : ∀ j < m, |y j| ≤ B) (hA : 0 ≤ A) (hB : 0 ≤ B) (q : ℕ) :
    |zConv n m x y q| ≤ n * (A * B) := by
  unfold zConv
  calc |∑ i ∈ range n, ∑ j ∈ range m, if i + j = q then x i * y j else 0|
      ≤ ∑ i ∈ range n, |∑ j ∈ range m, if i + j = q then x i * y j else 0| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range n, A * B := by
        refine sum_le_sum fun i hi ↦ ?_
        have hi' := mem_range.mp hi
        have h : (∑ j ∈ range m, if i + j = q then x i * y j else 0) =
            ∑ j ∈ range m, if q - i = j ∧ i ≤ q then x i * y j else 0 :=
          sum_congr rfl fun j _ ↦ by
            by_cases h : i + j = q
            · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩]
            · rw [ite_eq_right h, ite_eq_right (by omega)]
        rw [h]
        by_cases hq : i ≤ q
        · simp only [hq, and_true]
          rw [sum_ite_eq]
          split_ifs with hm
          · rw [abs_mul]
            exact mul_le_mul (hx i hi') (hy _ (mem_range.mp hm)) (abs_nonneg _) hA
          · simp [mul_nonneg hA hB]
        · simp only [hq, and_false, ↓reduceIte, sum_const_zero, abs_zero]
          exact mul_nonneg hA hB
    _ = n * (A * B) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Convolution coefficients vanish beyond the last possible sum of two supported indices. -/
theorem zconv_eq_zero_of_le {n m : ℕ} {x y : ℕ → ℤ} {q : ℕ} (hq : n + m ≤ q + 1) :
    zConv n m x y q = 0 := by
  unfold zConv
  exact sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ by
    rw [ite_eq_right (by have := mem_range.mp hi; have := mem_range.mp hj; omega)]

/-- **A numeric subtraction is slotwise.** When a row is at least the constant row `c` and every
slot of the difference stays below `2^b` with `c + 2^b ≤ 2^W`, no slot of the row is below `c`:
a borrow would leave a slot of at least `2^W - c`. -/
theorem le_slot_of_sub_slotsBelow {W b c : ℕ} (hW : 0 < W) (hb : c + 2 ^ b ≤ 2 ^ W) :
    ∀ {n x : ℕ}, x < 2 ^ (W * n) → constSlots W n c ≤ x →
      (∀ k < n, slot W k (x - constSlots W n c) < 2 ^ b) → ∀ k < n, c ≤ slot W k x := by
  have hc : c < 2 ^ W := by have := Nat.one_le_two_pow (n := b); omega
  intro n
  induction n with
  | zero => intro x _ _ _ k hk; omega
  | succ n ih =>
    intro x hx hle hsl k hk
    have hpack := packSlots_slot hx
    set f : ℕ → ℕ := fun k ↦ slot W k x
    have hx0 : x = f 0 + packSlots W n (fun k ↦ f (k + 1)) * 2 ^ W := by
      conv_lhs => rw [← hpack]
      exact packSlots_succ_low W n f
    have hc0 : constSlots W (n + 1) c = c + constSlots W n c * 2 ^ W := by
      rw [constSlots_eq hW, constSlots_eq hW, packSlots_succ_low]
    set x' := packSlots W n (fun k ↦ f (k + 1))
    set c' := constSlots W n c
    have hf0 : f 0 < 2 ^ W := slot_lt _ _ _
    have hx' : x' < 2 ^ (W * n) := packSlots_lt fun k _ ↦ slot_lt _ _ _
    have hslx : ∀ k, slot W (k + 1) x = slot W k x' := fun k ↦ by
      rw [hx0, show 2 ^ W = 2 ^ (W * 1) by rw [Nat.mul_one],
        slot_add_mul_pow (by rw [Nat.mul_one]; exact hf0), ite_eq_right (by omega),
        Nat.add_sub_cancel]
    by_cases h0 : c ≤ f 0
    · have hle' : c' ≤ x' := by
        by_contra hlt
        rw [not_le] at hlt
        have : x < c + c' * 2 ^ W := by
          rw [hx0]
          have := Nat.mul_le_mul_right (2 ^ W) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_mul] at this
          omega
        rw [hc0] at hle
        omega
      have hsub : x - constSlots W (n + 1) c = (f 0 - c) + (x' - c') * 2 ^ W := by
        rw [hx0, hc0, Nat.sub_mul]
        have : c' * 2 ^ W ≤ x' * 2 ^ W := Nat.mul_le_mul_right _ hle'
        omega
      have hsl' : ∀ k < n, slot W k (x' - c') < 2 ^ b := by
        intro k hk'
        have h := hsl (k + 1) (by omega)
        rw [hsub, show 2 ^ W = 2 ^ (W * 1) by rw [Nat.mul_one],
          slot_add_mul_pow (by rw [Nat.mul_one]; omega), ite_eq_right (by omega),
          Nat.add_sub_cancel] at h
        exact h
      rcases k with _ | k
      · exact h0
      · rw [hslx]; exact ih hx' hle' hsl' k (by omega)
    · exfalso
      rw [not_le] at h0
      have hle' : c' + 1 ≤ x' := by
        rw [hx0, hc0] at hle
        by_contra hlt
        rw [not_le] at hlt
        have : x' * 2 ^ W ≤ c' * 2 ^ W := Nat.mul_le_mul_right _ (by omega)
        omega
      have hsub : x - constSlots W (n + 1) c = (f 0 + 2 ^ W - c) + (x' - c' - 1) * 2 ^ W := by
        rw [hx0, hc0]
        have : (c' + 1) * 2 ^ W ≤ x' * 2 ^ W := Nat.mul_le_mul_right _ hle'
        rw [Nat.sub_mul, Nat.sub_mul, one_mul]
        rw [Nat.add_mul, one_mul] at this
        omega
      have h := hsl 0 (by omega)
      have hlo : f 0 + 2 ^ W - c < 2 ^ (W * 1) := by rw [Nat.mul_one]; omega
      have hlo' : f 0 + 2 ^ W - c < 2 ^ W := by omega
      have hsub' : x - constSlots W (n + 1) c =
          (f 0 + 2 ^ W - c) + (x' - c' - 1) * 2 ^ (W * 1) := by rw [Nat.mul_one]; exact hsub
      rw [hsub', slot_add_mul_pow hlo, ite_eq_left (by omega), slot_of_lt hlo'] at h
      simp only [↓reduceIte] at h
      omega

/-- A nonempty constant row lies below one more than its coefficient times the highest slot place
value, provided that larger coefficient still fits the positive slot width. -/
theorem constSlots_lt_mul {W n c : ℕ} (hW : 0 < W) (hc : c + 1 < 2 ^ W) (hn : 0 < n) :
    constSlots W n c < (c + 1) * 2 ^ (W * (n - 1)) := by
  rw [constSlots_eq hW, packSlots_eq_sum]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction n' with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have hp : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by rw [Nat.mul_succ, pow_add, mul_comm]
    have hq : (c + 1) * 2 ^ (W * n) + c * 2 ^ (W * (n + 1)) ≤ (c + 1) * 2 ^ (W * (n + 1)) := by
      rw [hp]
      have h3 : (c + 1) * 2 ^ (W * n) ≤ 2 ^ W * 2 ^ (W * n) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith [h3]
    omega

/-- **A numeric subtraction modulo the top slot.** As `le_slot_of_sub_slotsBelow` for a row of
`n + 1` slots whose top slot is at least `c`, when only the low `n` slots of the difference are
checked. -/
theorem le_slot_of_sub_mod {W b c n x : ℕ} (hW : 0 < W) (hb : c + 2 ^ b < 2 ^ W) (hn : 0 < n)
    (hx : x < 2 ^ (W * (n + 1))) (htop : c ≤ slot W n x) (hle : constSlots W (n + 1) c ≤ x)
    (hsl : ∀ k < n, slot W k ((x - constSlots W (n + 1) c) % 2 ^ (W * n)) < 2 ^ b) :
    ∀ k < n, c ≤ slot W k x := by
  have hc : c + 1 < 2 ^ W := by have := Nat.one_le_two_pow (n := b); omega
  set lo := x % 2 ^ (W * n)
  set hi := x / 2 ^ (W * n)
  have hpos : 0 < 2 ^ (W * n) := by positivity
  have hxdec : x = lo + hi * 2 ^ (W * n) := by
    rw [Nat.mul_comm hi]; exact (Nat.mod_add_div x _).symm
  have hhi : hi = slot W n x := by
    rw [slot_eq, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]
    rwa [show W + W * n = W * (n + 1) by ring]
  have hC : constSlots W (n + 1) c = constSlots W n c + c * 2 ^ (W * n) := by
    rw [constSlots_eq hW, constSlots_eq hW, packSlots_succ]
  have hlo_lt : lo < 2 ^ (W * n) := Nat.mod_lt _ hpos
  have hcn := constSlots_lt_mul hW hc hn (n := n)
  have hcT : constSlots W n c < 2 ^ (W * n) := by
    rw [constSlots_eq hW]; exact packSlots_lt fun _ _ ↦ by omega
  have hslot_lo : ∀ k < n, slot W k lo = slot W k x := fun k hk ↦ by
    rw [slot_mod_two_pow hk]
  by_cases hcase : constSlots W n c ≤ lo
  · have hsub : x - constSlots W (n + 1) c = (lo - constSlots W n c) + (hi - c) * 2 ^ (W * n) := by
      rw [hxdec, hC, Nat.sub_mul]
      have : c * 2 ^ (W * n) ≤ hi * 2 ^ (W * n) := Nat.mul_le_mul_right _ (hhi ▸ htop)
      omega
    have hmod : (x - constSlots W (n + 1) c) % 2 ^ (W * n) = lo - constSlots W n c := by
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have h := le_slot_of_sub_slotsBelow hW hb.le hlo_lt hcase (fun k hk ↦ by
      rw [← hmod]; exact hsl k hk)
    intro k hk
    rw [← hslot_lo k hk]
    exact h k hk
  · exfalso
    rw [not_le] at hcase
    have hhi' : c + 1 ≤ hi := by
      by_contra h'
      rw [not_le] at h'
      have : hi * 2 ^ (W * n) ≤ c * 2 ^ (W * n) := Nat.mul_le_mul_right _ (by omega)
      rw [hxdec, hC] at hle
      omega
    have hsub : x - constSlots W (n + 1) c =
        (lo + 2 ^ (W * n) - constSlots W n c) + (hi - c - 1) * 2 ^ (W * n) := by
      rw [hxdec, hC, Nat.sub_mul, Nat.sub_mul, one_mul]
      have : (c + 1) * 2 ^ (W * n) ≤ hi * 2 ^ (W * n) := Nat.mul_le_mul_right _ hhi'
      rw [Nat.add_mul, one_mul] at this
      omega
    have hmod : (x - constSlots W (n + 1) c) % 2 ^ (W * n) =
        lo + 2 ^ (W * n) - constSlots W n c := by
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have h := hsl (n - 1) (by omega)
    rw [hmod, slot_eq] at h
    set y := lo + 2 ^ (W * n) - constSlots W n c
    have hy : y < 2 ^ (W * n) := by omega
    have hpn : 2 ^ (W * n) = 2 ^ W * 2 ^ (W * (n - 1)) := by
      rw [← pow_add]; congr 1; obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩; simp; ring
    have hq : y / 2 ^ (W * (n - 1)) < 2 ^ W := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpn]; exact hy
    rw [Nat.mod_eq_of_lt hq] at h
    have hge : (2 ^ W - (c + 1)) * 2 ^ (W * (n - 1)) ≤ y := by
      rw [Nat.sub_mul, ← hpn]; omega
    have := (Nat.le_div_iff_mul_le (by positivity)).mpr hge
    omega

/-- Concatenating an `a`-bit low block with a `b`-bit high block fits in `a+b` bits, including
zero-length blocks. -/
theorem lt_two_pow_add_mul {a b x y : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ b) :
    x + y * 2 ^ a < 2 ^ (a + b) := by
  rw [pow_add]
  have : (y + 1) * 2 ^ a ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right _ hy
  rw [mul_comm (2 ^ a)]
  nlinarith

namespace ResidualRows

variable (R : ResidualRows)

/-- The widths of the second half. -/
structure RParamSpec : Prop where
  /-- Spread series and product rows use slots of width 168. -/
  Wp : R.Wp = 168
  /-- Product-row spreading has capacity `2^9` slots, including the low slot. -/
  lgP : R.lgP = 9
  /-- The underlying compact series use slots of width 160. -/
  W : R.K.W = 160

/-- Every valid slot of a positive-width constant row is its constant coefficient when that
coefficient fits the slot width. -/
theorem slot_constSlots {w n c : ℕ} (hw : 0 < w) (hc : c < 2 ^ w) {k : ℕ} (hk : k < n) :
    slot w k (constSlots w n c) = c := by
  rw [constSlots_eq hw, slot_packed_eq (fun _ _ ↦ hc), ite_eq_left hk]

/-- A constant coefficient that fits a positive slot width gives a row confined to its requested
number of slots, including an empty row. -/
theorem constSlots_lt {w n c : ℕ} (hw : 0 < w) (hc : c < 2 ^ w) :
    constSlots w n c < 2 ^ (w * n) := by
  rw [constSlots_eq hw]; exact packSlots_lt fun _ _ ↦ hc

/-- Spreading at most 512 kernel slots from width 160 to width 168 preserves every valid slot
exactly. -/
theorem slot_spreadS (hR : R.RParamSpec) {n x : ℕ} (hn : n ≤ 512) (hx : x < 2 ^ (R.K.W * n))
    {t : ℕ} (ht : t < n) : slot R.Wp t (R.spreadS x) = slot R.K.W t x := by
  unfold spreadS
  exact ResidualKernel.slot_spread (by rw [hR.W, hR.Wp]; norm_num)
    (by rw [hR.lgP]; exact hn) hx ht

/-- The same spreading operation preserves the occupied length of a row of at most 512 kernel
coefficients. -/
theorem spreadS_lt (hR : R.RParamSpec) {n x : ℕ} (hn : n ≤ 512) (hx : x < 2 ^ (R.K.W * n)) :
    R.spreadS x < 2 ^ (R.Wp * n) := by
  unfold spreadS
  exact ResidualKernel.spread_lt (by rw [hR.W, hR.Wp]; norm_num)
    (by rw [hR.lgP]; exact hn) hx

/-! ### Profile series in the product layout -/

/-- For the eleven named profile series, the product-layout selector spreads the series then
discards its leading slot. -/
theorem profSAt_eq (pst : ℕ → ℕ) (j : ℕ) {p : ℕ} (hp : p < 11) :
    R.profSAt pst j p = Nat.shiftRight (R.spreadS (R.K.profSeriesOf pst j p)) R.Wp := by
  interval_cases p <;> rfl

/-- The coefficient `t` of a profile series (its slot `t + 1`, above the low slot) is slot `t`
of the spread series without the low slot. -/
theorem slot_profSAt (hR : R.RParamSpec) (pst : ℕ → ℕ) (j : ℕ) {p n : ℕ} (hp : p < 11)
    (hn : n + 1 ≤ 512) (hx : R.K.profSeriesOf pst j p < 2 ^ (R.K.W * (n + 1))) {t : ℕ}
    (ht : t < n) :
    slot R.Wp t (R.profSAt pst j p) = slot R.K.W (t + 1) (R.K.profSeriesOf pst j p) := by
  rw [R.profSAt_eq pst j hp]
  change slot R.Wp t (R.spreadS (R.K.profSeriesOf pst j p) >>> R.Wp) = _
  rw [Nat.shiftRight_eq_div_pow,
    show 2 ^ R.Wp = 2 ^ (R.Wp * 1) by rw [Nat.mul_one], slot_div_two_pow,
    R.slot_spreadS hR hn hx (by omega)]

/-- A profile series with `n+1` valid kernel slots yields exactly `n` available product slots after
spreading and dropping the leading slot, within the 512-slot capacity. -/
theorem profSAt_lt (hR : R.RParamSpec) (pst : ℕ → ℕ) (j : ℕ) {p n : ℕ} (hp : p < 11)
    (hn : n + 1 ≤ 512) (hx : R.K.profSeriesOf pst j p < 2 ^ (R.K.W * (n + 1))) :
    R.profSAt pst j p < 2 ^ (R.Wp * n) := by
  rw [R.profSAt_eq pst j hp]
  change R.spreadS (R.K.profSeriesOf pst j p) >>> R.Wp < _
  rw [Nat.shiftRight_eq_div_pow]
  have h := R.spreadS_lt hR hn hx
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  rwa [show R.Wp * n + R.Wp = R.Wp * (n + 1) by ring]

private theorem slotBias_W_lt (hR : R.RParamSpec) : slotBias R.K.W < 2 ^ R.Wp := by
  rw [hR.W, hR.Wp, slotBias_succ 159]; norm_num

private theorem profXOf_eq (ps : ℕ → ℕ) (p s n : ℕ) :
    R.profXOf ps p s n = R.cst s (slotBias R.K.W) +
      (ps p + R.cst (n - pLen p - s) (slotBias R.K.W) * 2 ^ (R.Wp * pLen p)) * 2 ^ (R.Wp * s) := by
  unfold profXOf
  rw [show R.Wp * (pLen p + s) = R.Wp * pLen p + R.Wp * s by ring, pow_add]
  simp only [Nat.add_eq, Nat.mul_eq]
  ring

/-- A shifted profile series: its coefficients in the slots `s` to `s + pLen p - 1`, the bias of
width `W` elsewhere. -/
theorem slot_profXOf (hR : R.RParamSpec) {ps : ℕ → ℕ} {p s n : ℕ}
    (hps : ps p < 2 ^ (R.Wp * pLen p)) (hn : s + pLen p ≤ n) {t : ℕ} (ht : t < n) :
    slot R.Wp t (R.profXOf ps p s n) =
      if s ≤ t ∧ t < s + pLen p then slot R.Wp (t - s) (ps p) else slotBias R.K.W := by
  have hb := R.slotBias_W_lt hR
  have hW : 0 < R.Wp := by rw [hR.Wp]; norm_num
  rw [R.profXOf_eq]
  unfold cst
  rw [slot_add_mul_pow (constSlots_lt hW hb)]
  by_cases h1 : t < s
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
    exact slot_constSlots hW hb h1
  · rw [ite_eq_right h1, slot_add_mul_pow hps]
    by_cases h2 : t - s < pLen p
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
      exact slot_constSlots hW hb (by omega)

/-- Shifting a profile series and filling unused slots with the signed bias gives a row that fits
its requested output length, when the shifted source fits that length. -/
theorem profXOf_lt (hR : R.RParamSpec) {ps : ℕ → ℕ} {p s n : ℕ}
    (hps : ps p < 2 ^ (R.Wp * pLen p)) (hn : s + pLen p ≤ n) :
    R.profXOf ps p s n < 2 ^ (R.Wp * n) := by
  have hb := R.slotBias_W_lt hR
  have hW : 0 < R.Wp := by rw [hR.Wp]; norm_num
  rw [R.profXOf_eq]
  have h1 : ps p + R.cst (n - pLen p - s) (slotBias R.K.W) * 2 ^ (R.Wp * pLen p) <
      2 ^ (R.Wp * (n - s)) := by
    have hc := constSlots_lt (n := n - pLen p - s) hW hb
    calc ps p + R.cst (n - pLen p - s) (slotBias R.K.W) * 2 ^ (R.Wp * pLen p)
        < 2 ^ (R.Wp * pLen p) + (2 ^ (R.Wp * (n - pLen p - s)) - 1) * 2 ^ (R.Wp * pLen p) := by
          have : R.cst (n - pLen p - s) (slotBias R.K.W) ≤ 2 ^ (R.Wp * (n - pLen p - s)) - 1 := by
            unfold cst; omega
          have := Nat.mul_le_mul_right (2 ^ (R.Wp * pLen p)) this
          omega
      _ = 2 ^ (R.Wp * (n - s)) := by
          have hpos : 0 < 2 ^ (R.Wp * (n - pLen p - s)) := by positivity
          rw [Nat.sub_mul, one_mul, ← pow_add, show R.Wp * (n - pLen p - s) + R.Wp * pLen p =
            R.Wp * (n - s) by rw [← Nat.mul_add]; congr 1; omega]
          have : 2 ^ (R.Wp * pLen p) ≤ 2 ^ (R.Wp * (n - s)) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
          omega
  have h0 := constSlots_lt (n := s) hW hb
  calc R.cst s (slotBias R.K.W) +
        (ps p + R.cst (n - pLen p - s) (slotBias R.K.W) * 2 ^ (R.Wp * pLen p)) * 2 ^ (R.Wp * s)
      < 2 ^ (R.Wp * s) + (2 ^ (R.Wp * (n - s)) - 1) * 2 ^ (R.Wp * s) := by
        have := Nat.mul_le_mul_right (2 ^ (R.Wp * s)) (Nat.le_sub_one_of_lt h1)
        unfold cst at *
        omega
    _ = 2 ^ (R.Wp * n) := by
        rw [Nat.sub_mul, one_mul, ← pow_add, show R.Wp * (n - s) + R.Wp * s = R.Wp * n by
          rw [← Nat.mul_add]; congr 1; omega]
        have : 2 ^ (R.Wp * s) ≤ 2 ^ (R.Wp * n) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
        omega

/-! ### Profile combinations -/

/-- Each of the fourteen profile combinations references only the eleven valid profile series, with
every shifted source contained in the combination window. -/
theorem comboTerms_shape :
    ∀ g < 14, ∀ x ∈ comboTerms g, x.2.1 < 11 ∧ x.2.2 + pLen x.2.1 ≤ gLen g := by
  decide

/-- The absolute integer coefficient sum of each of the fourteen profile combinations is at most
six, controlling its rounded magnitude. -/
theorem comboTerms_coef : ∀ g < 14, ((comboTerms g).map fun x ↦ x.1.natAbs).sum ≤ 6 := by
  decide

/-- The signed coefficient `t` of the spread profile series `p` (offset `slotBias W`). -/
def pv (ps : ℕ → ℕ) (p t : ℕ) : ℤ := (slot R.Wp t (ps p) : ℤ) - slotBias R.K.W

/-- The coefficient `t` of the profile series `p` shifted by `s`. -/
def pvShift (ps : ℕ → ℕ) (p s t : ℕ) : ℤ := if s ≤ t ∧ t < s + pLen p then R.pv ps p (t - s) else 0

/-- The value of the profile combination `g` at the coefficient `t`, rounded from `2^kg`. -/
def comboVal (ps : ℕ → ℕ) (g t : ℕ) : ℤ :=
  (((comboTerms g).map fun x ↦ x.1 * R.pvShift ps x.2.1 x.2.2 t).sum + ((2 ^ (R.kg - 1) : ℕ) : ℤ)) /
    ((2 ^ R.kg : ℕ) : ℤ)

/-- The rounding parameters of the profile combinations. -/
structure GParamSpec : Prop where
  /-- Profile combinations are rounded to the product scale by division by `2^45`. -/
  kg : R.kg = 45
  /-- The packed profile-combination rounding uses intermediate offset `2^118`. -/
  βg : R.βg = 2 ^ 118
  /-- Rounded profile-combination coefficients are stored with offset `2^63`. -/
  cg : R.cg = 2 ^ 63

private theorem coefPosNeg_toNat (xs : List (ℤ × ℕ × ℕ)) (f : ℤ × ℕ × ℕ → ℕ) :
    coefPosSum (xs.map fun x ↦ (x.1.toNat, (-x.1).toNat, f x)) +
      coefNegSum (xs.map fun x ↦ (x.1.toNat, (-x.1).toNat, f x)) =
        (xs.map fun x ↦ x.1.natAbs).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x.1.toNat + coefPosSum _) + ((-x.1).toNat + coefNegSum _) = _
    rw [List.map_cons, List.sum_cons, ← ih]
    omega

/-- **The profile combinations.** With the profile series below `2^105` in absolute value, slot
`t` of the combination `g` is its rounded value offset by `cg`. -/
theorem slot_comboOf (hR : R.RParamSpec) (hG : R.GParamSpec) {ps : ℕ → ℕ}
    (hps : ∀ p < 11, ps p < 2 ^ (R.Wp * pLen p))
    (hpv : ∀ p < 11, ∀ t < pLen p, |R.pv ps p t| ≤ 2 ^ 105) {g : ℕ} (hg : g < 14) :
    R.comboOf ps g < 2 ^ (R.Wp * gLen g) ∧
      ∀ t < gLen g, (slot R.Wp t (R.comboOf ps g) : ℤ) = R.comboVal ps g t + R.cg := by
  have hW0 : 0 < R.Wp := by rw [hR.Wp]; norm_num
  have hsh := comboTerms_shape g hg
  have hco := comboTerms_coef g hg
  have hslotx : ∀ x ∈ comboTerms g, ∀ t < gLen g,
      (slot R.Wp t (R.profXOf ps x.2.1 x.2.2 (gLen g)) : ℤ) - slotBias R.K.W =
        R.pvShift ps x.2.1 x.2.2 t := by
    intro x hx t ht
    rw [R.slot_profXOf hR (hps _ (hsh x hx).1) (hsh x hx).2 ht, pvShift, pv]
    split_ifs <;> simp
  have hslot_lt : ∀ x ∈ comboTerms g, ∀ t < gLen g,
      slot R.Wp t (R.profXOf ps x.2.1 x.2.2 (gLen g)) < 2 ^ R.K.W := by
    intro x hx t ht
    rw [R.slot_profXOf hR (hps _ (hsh x hx).1) (hsh x hx).2 ht]
    split_ifs with h
    · have h1 := hpv _ (hsh x hx).1 (t - x.2.2) (by omega)
      unfold pv at h1
      rw [abs_le] at h1
      rw [hR.W, slotBias_succ 159] at h1
      push_cast at h1
      have : (slot R.Wp (t - x.2.2) (ps x.2.1) : ℤ) < 2 ^ 160 := by linarith [h1.2]
      rw [hR.W]; exact_mod_cast this
    · rw [hR.W, slotBias_succ 159]; norm_num
  have hsum := coefPosNeg_toNat (comboTerms g) fun x ↦ R.profXOf ps x.2.1 x.2.2 (gLen g)
  have hcomb : ∀ t < gLen g,
      combValueN R.K.W (((comboTerms g).map fun x ↦
        (x.1.toNat, (-x.1).toNat, R.profXOf ps x.2.1 x.2.2 (gLen g))).map
          fun c ↦ (c.1, c.2.1, slot R.Wp t c.2.2)) =
      ((comboTerms g).map fun x ↦ x.1 * R.pvShift ps x.2.1 x.2.2 t).sum := by
    intro t ht
    unfold combValueN
    simp only [List.map_map]
    refine congrArg (List.sum (α := ℤ)) (List.map_congr_left fun x hx ↦ ?_)
    simp only [Function.comp_apply]
    rw [← hslotx x hx t ht, show (2 ^ (R.K.W - 1) : ℕ) = slotBias R.K.W by
      rw [hR.W]; exact (slotBias_succ 159).symm]
    have : ((x.1.toNat : ℤ) - ((-x.1).toNat : ℤ)) = x.1 := by omega
    rw [this]
  have hbound : ∀ t < gLen g,
      |((comboTerms g).map fun x ↦ x.1 * R.pvShift ps x.2.1 x.2.2 t).sum| ≤ 6 * 2 ^ 105 := by
    intro t ht
    have h1 := abs_list_sum_mul_le (comboTerms g) (·.1) (fun x ↦ R.pvShift ps x.2.1 x.2.2 t)
      (B := 2 ^ 105) fun x hx ↦ by
        unfold pvShift
        split_ifs with h
        · exact hpv _ (hsh x hx).1 _ (by omega)
        · simp
    have h2 : ((((comboTerms g).map fun x ↦ x.1.natAbs).sum : ℕ) : ℤ) ≤ ((6 : ℕ) : ℤ) :=
      Nat.cast_le.mpr hco
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℤ) ≤ 2 ^ 105)
    simpa using this
  have hβ : (coefPosSum ((comboTerms g).map fun x ↦
        (x.1.toNat, (-x.1).toNat, R.profXOf ps x.2.1 x.2.2 (gLen g))) +
      coefNegSum ((comboTerms g).map fun x ↦
        (x.1.toNat, (-x.1).toNat, R.profXOf ps x.2.1 x.2.2 (gLen g)))) * 2 ^ (R.K.W - 1) ≤
      R.βg * 2 ^ R.kg := by
    rw [hsum, hR.W, hG.βg, hG.kg]
    calc ((comboTerms g).map fun x ↦ x.1.natAbs).sum * 2 ^ (160 - 1) ≤ 6 * 2 ^ 159 := by gcongr
      _ ≤ 2 ^ 118 * 2 ^ 45 := by norm_num
  have hfit : 2 ^ (R.kg - 1) + R.βg * 2 ^ R.kg +
      (coefPosSum ((comboTerms g).map fun x ↦
        (x.1.toNat, (-x.1).toNat, R.profXOf ps x.2.1 x.2.2 (gLen g))) +
      coefNegSum ((comboTerms g).map fun x ↦
        (x.1.toNat, (-x.1).toNat, R.profXOf ps x.2.1 x.2.2 (gLen g)))) * 2 ^ R.K.W <
      2 ^ R.Wp := by
    rw [hsum, hR.W, hG.βg, hG.kg, hR.Wp]
    calc 2 ^ (45 - 1) + 2 ^ 118 * 2 ^ 45 + ((comboTerms g).map fun x ↦ x.1.natAbs).sum * 2 ^ 160
        ≤ 2 ^ 44 + 2 ^ 118 * 2 ^ 45 + 6 * 2 ^ 160 := by gcongr
      _ < 2 ^ 168 := by norm_num
  have hval : ∀ t < gLen g, |(combValueN R.K.W (((comboTerms g).map fun x ↦
        (x.1.toNat, (-x.1).toNat, R.profXOf ps x.2.1 x.2.2 (gLen g))).map
          fun c ↦ (c.1, c.2.1, slot R.Wp t c.2.2)) + ((2 ^ (R.kg - 1) : ℕ) : ℤ)) /
        ((2 ^ R.kg : ℕ) : ℤ)| ≤ R.cg := by
    intro t ht
    rw [hcomb t ht, hG.kg, hG.cg]
    have h := abs_le.mp (hbound t ht)
    rw [abs_le]
    push_cast
    constructor
    · rw [Int.le_ediv_iff_mul_le (by norm_num)]; linarith [h.1]
    · exact (Int.ediv_le_iff_le_mul (by norm_num)).mpr (by linarith [h.2])
  obtain ⟨hlt, hsl⟩ := slot_packedRoundComb_sub (W := R.Wp) (w := R.K.W) (m := gLen g)
    (by rw [hR.W]; norm_num) (by rw [hG.kg]; norm_num) (by rw [hG.kg, hR.Wp]; norm_num)
    (fun c hmem ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
      exact R.profXOf_lt hR (hps _ (hsh x hx).1) (hsh x hx).2)
    (fun c hmem t ht ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
      exact hslot_lt x hx t ht) hβ hfit (by rw [hG.cg, hG.βg]; norm_num) hval
  refine ⟨hlt, fun t ht ↦ ?_⟩
  unfold comboOf cst
  rw [Nat.sub_eq, hsl t ht, hcomb t ht]
  rfl

/-! ### Field series in the product layout -/

/-- For the sixteen field series, the product-layout selector is exactly the spread of the
corresponding kernel series. -/
theorem fieldSAt_eq (st : ℕ → ℕ) (a j : ℕ) {p : ℕ} (hp : p < 16) :
    R.fieldSAt st a j p = R.spreadS (R.K.fieldSeriesOf st a j p) := by
  interval_cases p <;> rfl

/-- The rounding parameters of the field series. -/
structure FParamSpec : Prop where
  /-- Field series are rounded to the product scale by division by `2^44`. -/
  kf : R.kf = 44
  /-- The packed field rounding uses intermediate offset `2^116`. -/
  βf : R.βf = 2 ^ 116
  /-- Rounded field coefficients are stored with offset `2^66`. -/
  cf : R.cf = 2 ^ 66

/-- The value of a spread series slot rounded to the product scale. -/
def xVal (fs l : ℕ) : ℤ := ((slot R.Wp l fs : ℤ) - slotBias R.K.W + 2 ^ 43) / 2 ^ 44

/-- **The field series at the product scale.** With the slots of a spread series within `2^110`
of the bias, the rounded row has the slots `xVal + cf`. -/
theorem slot_fieldXOf (hR : R.RParamSpec) (hF : R.FParamSpec) {fs p : ℕ}
    (hfs : fs < 2 ^ (R.Wp * (fLen p + 1)))
    (hslot : ∀ l < fLen p + 1, |(slot R.Wp l fs : ℤ) - slotBias R.K.W| ≤ 2 ^ 110) :
    R.fieldXOf fs p < 2 ^ (R.Wp * (fLen p + 1)) ∧
      ∀ l < fLen p + 1, (slot R.Wp l (R.fieldXOf fs p) : ℤ) = R.xVal fs l + R.cf := by
  have hb : (slotBias R.K.W : ℤ) = 2 ^ 159 := by rw [hR.W, slotBias_succ 159]; norm_num
  have hy : ∀ l < fLen p + 1, slot R.Wp l fs < 2 ^ R.K.W := by
    intro l hl
    have h := abs_le.mp (hslot l hl)
    rw [hb] at h
    have : (slot R.Wp l fs : ℤ) < 2 ^ 160 := by linarith [h.2]
    rw [hR.W]; exact_mod_cast this
  have h := slot_roundRow_sub (W := R.Wp) (w := R.K.W) (m := fLen p + 1) (k := R.kf) (β := R.βf)
    (c := R.cf) (by rw [hR.W]; norm_num) (by rw [hF.kf]; norm_num)
    (by rw [hF.kf, hR.Wp]; norm_num) hfs hy (by rw [hR.W, hF.βf, hF.kf]; norm_num)
    (by rw [hR.W, hF.βf, hF.kf, hR.Wp]; norm_num) (by rw [hF.cf, hF.βf]; norm_num)
    (fun l hl ↦ by
      have h1 := abs_le.mp (hslot l hl)
      rw [hb] at h1
      rw [hF.kf, hF.cf, hR.W, abs_le]
      push_cast
      constructor
      · rw [Int.le_ediv_iff_mul_le (by norm_num)]; linarith [h1.1]
      · exact (Int.ediv_le_iff_le_mul (by norm_num)).mpr (by linarith [h1.2]))
  refine ⟨h.1, fun l hl ↦ ?_⟩
  unfold fieldXOf cst
  rw [Nat.sub_eq, h.2 l hl, xVal, hF.kf, hR.W, slotBias_succ 159]
  push_cast
  rfl

/-! ### Padded field rows -/

/-- The coefficient `t` of the padded rounded field series `x` of index `p` (offset `cf`
removed): the even series as they are, the odd ones with a zero coefficient above (`top`) or
below. -/
def xpVal (x p : ℕ) (top : Bool) (t : ℕ) : ℤ :=
  if fLen p = 301 then (slot R.Wp (t + 1) x : ℤ) - R.cf
  else if top then (if t < 300 then (slot R.Wp (t + 1) x : ℤ) - R.cf else 0)
  else if t = 0 then 0 else (slot R.Wp t x : ℤ) - R.cf

/-- Every compact odd-field series has 300 or 301 coefficients, according to its prescribed
frequency parity. -/
theorem fLen_cases (p : ℕ) : fLen p = 300 ∨ fLen p = 301 := by
  unfold fLen; cases Nat.ble 8 p && Nat.ble p 12 <;> simp

/-- **Padded field rows.** -/
theorem slot_padX (hR : R.RParamSpec) (hF : R.FParamSpec) {x p : ℕ} (top : Bool)
    (hx : x < 2 ^ (R.Wp * (fLen p + 1))) :
    R.padX x p top < 2 ^ (R.Wp * 301) ∧
      ∀ t < 301, (slot R.Wp t (R.padX x p top) : ℤ) = R.xpVal x p top t + R.cf := by
  have hW : 0 < R.Wp := by rw [hR.Wp]; norm_num
  have hcf : R.cf < 2 ^ R.Wp := by rw [hF.cf, hR.Wp]; norm_num
  have hsh : ∀ t, slot R.Wp t (x >>> R.Wp) = slot R.Wp (t + 1) x := fun t ↦ by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ R.Wp = 2 ^ (R.Wp * 1) by rw [Nat.mul_one],
      slot_div_two_pow]
  have hshlt : ∀ n, x < 2 ^ (R.Wp * (n + 1)) → x >>> R.Wp < 2 ^ (R.Wp * n) := fun n h ↦ by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    rwa [show R.Wp * n + R.Wp = R.Wp * (n + 1) by ring]
  unfold padX xpVal
  simp only [show Nat.shiftRight x R.Wp = x >>> R.Wp from rfl]
  rcases fLen_cases p with h | h
  · rw [h] at hx ⊢
    simp only [show Nat.beq 300 301 = false from rfl, Bool.cond_false, show (300 : ℕ) ≠ 301 by
      norm_num, ↓reduceIte]
    have h300 := hshlt 300 hx
    cases top
    · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      have hlt : (x >>> R.Wp) * 2 ^ R.Wp + R.cf < 2 ^ (R.Wp * 301) := by
        calc (x >>> R.Wp) * 2 ^ R.Wp + R.cf < (x >>> R.Wp) * 2 ^ R.Wp + 2 ^ R.Wp := by omega
          _ = (x >>> R.Wp + 1) * 2 ^ R.Wp := by ring
          _ ≤ 2 ^ (R.Wp * 300) * 2 ^ R.Wp := Nat.mul_le_mul_right _ h300
          _ = 2 ^ (R.Wp * 301) := by rw [← pow_add]; ring_nf
      refine ⟨hlt, fun t ht ↦ ?_⟩
      rw [Nat.add_eq, Nat.mul_eq, add_comm, show (x >>> R.Wp) * 2 ^ R.Wp =
        (x >>> R.Wp) * 2 ^ (R.Wp * 1) by rw [Nat.mul_one], slot_add_mul_pow (by rwa [Nat.mul_one])]
      by_cases ht0 : t = 0
      · subst ht0; rw [ite_eq_left (by norm_num), ite_eq_left rfl, slot_of_lt hcf]; simp
      · rw [ite_eq_right (by omega), ite_eq_right ht0, hsh, Nat.sub_add_cancel (by omega)]
        ring
    · simp only [Bool.cond_true, ↓reduceIte]
      have hlt : x >>> R.Wp + R.cf * 2 ^ (R.Wp * 300) < 2 ^ (R.Wp * 301) := by
        calc x >>> R.Wp + R.cf * 2 ^ (R.Wp * 300) < 2 ^ (R.Wp * 300) + R.cf * 2 ^ (R.Wp * 300) := by
              omega
          _ = (R.cf + 1) * 2 ^ (R.Wp * 300) := by ring
          _ ≤ 2 ^ R.Wp * 2 ^ (R.Wp * 300) := Nat.mul_le_mul_right _ hcf
          _ = 2 ^ (R.Wp * 301) := by rw [← pow_add]; ring_nf
      refine ⟨hlt, fun t ht ↦ ?_⟩
      rw [Nat.add_eq, Nat.mul_eq, slot_add_mul_pow h300]
      by_cases ht3 : t < 300
      · rw [ite_eq_left ht3, ite_eq_left ht3, hsh]; ring
      · rw [ite_eq_right ht3, ite_eq_right ht3, show t - 300 = 0 by omega, slot_of_lt hcf]; simp
  · rw [h] at hx ⊢
    simp only [show Nat.beq 301 301 = true from rfl, Bool.cond_true, ↓reduceIte]
    refine ⟨hshlt 301 hx, fun t ht ↦ ?_⟩
    rw [hsh]; ring

/-! ### Residual rows -/

/-- The parameters of the residual rows. -/
structure OParamSpec : Prop where
  /-- Field-only parts are multiplied by `2^16` to reach the residual product scale. -/
  sF : R.sF = 16
  /-- Field-only rows are brought to offset `2^110` before the product-scale shift. -/
  cF : R.cF = 2 ^ 110
  /-- Residual rows use 144-bit slots, with signed values offset by `2^143`. -/
  wR : R.wR = 144

/-- The constant packed row casts to the signed positional polynomial with the same constant
coefficient, before any bias cancellation. -/
theorem cast_cst (hR : R.RParamSpec) (n c : ℕ) :
    (R.cst n c : ℤ) = zPack R.Wp n fun _ ↦ (c : ℤ) := by
  unfold cst
  rw [constSlots_eq (by rw [hR.Wp]; norm_num), cast_packSlots]

/-- **The field-only series.** -/
theorem onlyFOf_spec (hR : R.RParamSpec) (hO : R.OParamSpec) {fs p : ℕ} {Fv : ℕ → ℤ}
    (hfs : fs < 2 ^ (R.Wp * (fLen p + 1)))
    (hs : ∀ i < fLen p, (slot R.Wp (i + 1) fs : ℤ) = Fv i + slotBias R.K.W)
    (hb : ∀ i < fLen p, |Fv i| ≤ R.cF) :
    R.onlyFOf fs p < 2 ^ (R.Wp * fLen p) ∧
      (R.onlyFOf fs p : ℤ) = zPack R.Wp (fLen p) fun i ↦ Fv i + R.cF := by
  have hW : 0 < R.Wp := by rw [hR.Wp]; norm_num
  have hB : (slotBias R.K.W : ℤ) = 2 ^ 159 := by rw [hR.W, slotBias_succ 159]; norm_num
  have hsh : fs >>> R.Wp < 2 ^ (R.Wp * fLen p) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    rwa [show R.Wp * fLen p + R.Wp = R.Wp * (fLen p + 1) by ring]
  have hslot : ∀ i, slot R.Wp i (fs >>> R.Wp) = slot R.Wp (i + 1) fs := fun i ↦ by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ R.Wp = 2 ^ (R.Wp * 1) by rw [Nat.mul_one],
      slot_div_two_pow]
  have hge : ∀ i < fLen p, slotBias R.K.W - R.cF ≤ slot R.Wp i (fs >>> R.Wp) := by
    intro i hi
    have h1 := hs i hi
    have h2 := (abs_le.mp (hb i hi)).1
    rw [hslot]
    have : ((slotBias R.K.W - R.cF : ℕ) : ℤ) ≤ slot R.Wp (i + 1) fs := by
      rw [Nat.cast_sub (by rw [hR.W, slotBias_succ 159, hO.cF]; norm_num)]; linarith
    exact_mod_cast this
  unfold onlyFOf cst
  rw [Nat.sub_eq, show Nat.shiftRight fs R.Wp = fs >>> R.Wp from rfl,
    slot_sub_constSlots hW hsh hge]
  refine ⟨packSlots_lt fun i _ ↦ lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt _ _ _), ?_⟩
  rw [cast_packSlots]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  dsimp only
  rw [Nat.cast_sub (hge i hi'), hslot, hs i hi', Nat.cast_sub
    (by rw [hR.W, slotBias_succ 159, hO.cF]; norm_num)]
  ring

/-- The residual row of the component `k` at the coefficient `n`: the products of the rounded
field series and profile combinations, the field-only parts at `2^sF` in their place, and the
offset `2^(wR - 1)`. -/
def resTarget (xv gv Fv : ℕ → ℕ → ℤ) (k n : ℕ) : ℤ :=
  ((prodTerms k).map fun t ↦ zConv 301 302 (xv t.1) (gv t.2) n).sum +
    2 ^ R.sF * ((onlyTerms k).map fun p ↦
      if onlyOff k ≤ n ∧ n - onlyOff k < fLen p then Fv p (n - onlyOff k) else 0).sum +
    if n < 602 then 2 ^ (R.wR - 1) else 0

/-- Every residual component uses at most six convolution products, including the fallback component
selector. -/
theorem prodTerms_length_le {k : ℕ} : (prodTerms k).length ≤ 6 := by
  unfold prodTerms; cases Nat.beq k 0 <;> cases Nat.beq k 1 <;> simp

/-- A residual component uses at most two field-only series of matching compact length, and each
shifted series ends before slot 452. -/
theorem onlyTerms_spec {k : ℕ} : (onlyTerms k).length ≤ 2 ∧ ∀ p ∈ onlyTerms k,
    fLen p = fLen ((onlyTerms k).headD 0) ∧ fLen p + onlyOff k ≤ 452 := by
  unfold onlyTerms onlyOff
  cases h0 : Nat.beq k 0 <;> cases h1 : Nat.beq k 1 <;> cases h2 : Nat.beq k 2 <;>
    simp [fLen]

/-- The value of the products of the residual row `k`, the field rows `xp` and the combinations
`cb` read through their slots. -/
private theorem cast_prodSumOf {xp : ℕ → Bool → ℕ} {cb : ℕ → ℕ} {k : ℕ}
    {a b : ℕ → ℕ → ℤ}
    (hx : ∀ t ∈ prodTerms k, (xp t.1 (Nat.beq k 2) : ℤ) = zPack R.Wp 301 (a t.1))
    (hg : ∀ t ∈ prodTerms k, (cb t.2 : ℤ) = zPack R.Wp 302 (b t.2)) :
    (prodSumOf xp cb k : ℤ) = zPack R.Wp 603 fun q ↦
      ((prodTerms k).map fun t ↦ zConv 301 302 (a t.1) (b t.2) q).sum := by
  unfold prodSumOf
  rw [listRowSum_eq_sum, Nat.cast_list_sum, List.map_map, ← list_sum_pval]
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  simp only [Function.comp_apply, Nat.mul_eq, Nat.cast_mul]
  rw [hx t ht, hg t ht, zPack_mul]

private theorem cast_prodField (hR : R.RParamSpec) {xp : ℕ → Bool → ℕ} {k : ℕ}
    {a : ℕ → ℕ → ℤ}
    (hx : ∀ t ∈ prodTerms k, (xp t.1 (Nat.beq k 2) : ℤ) = zPack R.Wp 301 (a t.1)) :
    ((prodFieldSumOf xp k * R.cst 302 1 : ℕ) : ℤ) = zPack R.Wp 603 fun q ↦
      ((prodTerms k).map fun t ↦ zConv 301 302 (a t.1) (fun _ ↦ 1) q).sum := by
  unfold prodFieldSumOf
  rw [Nat.cast_mul, listRowSum_eq_sum, Nat.cast_list_sum, List.map_map, R.cast_cst hR]
  have h : ((prodTerms k).map ((Nat.cast : ℕ → ℤ) ∘ fun t ↦ xp t.1 (Nat.beq k 2))).sum =
      zPack R.Wp 301 fun i ↦ ((prodTerms k).map fun t ↦ a t.1 i).sum := by
    rw [← list_sum_pval]
    exact congrArg List.sum (List.map_congr_left fun t ht ↦ hx t ht)
  rw [h, zPack_mul]
  exact zPack_congr fun q _ ↦ by rw [show ((1 : ℕ) : ℤ) = 1 from rfl, zconv_list_left]

/-- The value of `prodComboOnesOf` as a polynomial in `2^Wp`: the constant row of ones convolved
with the sum of the product rows. -/
theorem cast_prodComboOnes (hR : R.RParamSpec) {cb : ℕ → ℕ} {k : ℕ} {b : ℕ → ℕ → ℤ}
    (hg : ∀ t ∈ prodTerms k, (cb t.2 : ℤ) = zPack R.Wp 302 (b t.2)) :
    (R.prodComboOnesOf cb k : ℤ) = zPack R.Wp 603 fun q ↦
      ((prodTerms k).map fun t ↦ zConv 301 302 (fun _ ↦ 1) (b t.2) q).sum := by
  unfold prodComboOnesOf
  rw [Nat.mul_eq, Nat.cast_mul, listRowSum_eq_sum, Nat.cast_list_sum, List.map_map,
    R.cast_cst hR]
  have h : ((prodTerms k).map ((Nat.cast : ℕ → ℤ) ∘ fun t ↦ cb t.2)).sum =
      zPack R.Wp 302 fun j ↦ ((prodTerms k).map fun t ↦ b t.2 j).sum := by
    rw [← list_sum_pval]
    exact congrArg List.sum (List.map_congr_left fun t ht ↦ hg t ht)
  rw [h, zPack_mul]
  exact zPack_congr fun q _ ↦ by rw [show ((1 : ℕ) : ℤ) = 1 from rfl, zconv_list_right]

/-- The product of the two constant rows of ones as a polynomial in `2^Wp`. -/
theorem cast_ones (hR : R.RParamSpec) :
    ((R.cst 301 1 * R.cst 302 1 : ℕ) : ℤ) =
      zPack R.Wp 603 (zConv 301 302 (fun _ ↦ 1) fun _ ↦ 1) := by
  rw [Nat.cast_mul, R.cast_cst hR, R.cast_cst hR, zPack_mul]
  rfl

/-- Multiplying by `2^(sF + Wp * off)` moves a polynomial in `2^Wp` up by `off` places and scales
it by `2^sF`. -/
theorem cast_shift {L0 off : ℕ} (hL : L0 + off ≤ 603) (sF : ℕ)
    (f : ℕ → ℤ) :
    (2 ^ (sF + R.Wp * off) : ℤ) * zPack R.Wp L0 f = zPack R.Wp 603 fun q ↦
      2 ^ sF * (if off ≤ q ∧ q - off < L0 then f (q - off) else 0) := by
  rw [pow_add, mul_assoc, pval_shift, pval_extend R.Wp hL, zPack_smul]
  exact zPack_congr fun q _ ↦ by
    congr 1
    split_ifs <;> first | rfl | omega

/-- The value of a residual row as a polynomial in `2^Wp`. -/
private theorem cast_resRowOf (hR : R.RParamSpec) {xp : ℕ → Bool → ℕ} {fs cb : ℕ → ℕ} {k : ℕ}
    {xv gv Fv : ℕ → ℕ → ℤ}
    (hx : ∀ t ∈ prodTerms k, (xp t.1 (Nat.beq k 2) : ℤ) = zPack R.Wp 301 fun i ↦ xv t.1 i + R.cf)
    (hg : ∀ t ∈ prodTerms k, (cb t.2 : ℤ) = zPack R.Wp 302 fun j ↦ gv t.2 j + R.cg)
    (hf : ∀ p ∈ onlyTerms k, (R.onlyFOf (fs p) p : ℤ) =
      zPack R.Wp (fLen ((onlyTerms k).headD 0)) fun i ↦ Fv p i + R.cF)
    (hpos : ∀ q < 603, 0 ≤ R.resTarget xv gv Fv k q) :
    (R.resRowOf xp fs cb k : ℤ) = zPack R.Wp 603 (R.resTarget xv gv Fv k) := by
  obtain ⟨-, honly⟩ := onlyTerms_spec (k := k)
  set L0 := fLen ((onlyTerms k).headD 0)
  have hL : L0 + onlyOff k ≤ 603 := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil (onlyTerms k) (by
      unfold onlyTerms; cases Nat.beq k 0 <;> cases Nat.beq k 1 <;> simp)
    have := (honly p hp).2
    rw [(honly p hp).1] at this
    omega
  have hA1 := R.cast_prodSumOf (a := fun p i ↦ xv p i + R.cf) (b := fun g j ↦ gv g j + R.cg) hx hg
  have hA2 : (R.onlyRowOf fs k : ℤ) = zPack R.Wp 603 fun q ↦ 2 ^ R.sF *
      (if onlyOff k ≤ q ∧ q - onlyOff k < L0 then
        ((onlyTerms k).map fun p ↦ Fv p (q - onlyOff k) + R.cF).sum else 0) := by
    unfold onlyRowOf
    rw [Nat.mul_eq, Nat.cast_mul, listRowSum_eq_sum, Nat.cast_list_sum, List.map_map, mul_comm]
    have h : ((onlyTerms k).map ((Nat.cast : ℕ → ℤ) ∘ fun p ↦ R.onlyFOf (fs p) p)).sum =
        zPack R.Wp L0 fun i ↦ ((onlyTerms k).map fun p ↦ Fv p i + R.cF).sum := by
      rw [← list_sum_pval]
      exact congrArg List.sum (List.map_congr_left fun p hp ↦ hf p hp)
    push_cast
    rw [h, R.cast_shift hL]
  have hA3 : (((prodTerms k).length * R.cf * R.cg * (R.cst 301 1 * R.cst 302 1) : ℕ) : ℤ) =
      zPack R.Wp 603 fun q ↦ ((prodTerms k).length * R.cf * R.cg : ℤ) *
        zConv 301 302 (fun _ ↦ 1) (fun _ ↦ 1) q := by
    rw [Nat.cast_mul, R.cast_ones hR, zPack_smul]; push_cast; rfl
  have hA4 : (R.cst 602 (2 ^ (R.wR - 1)) : ℤ) =
      zPack R.Wp 603 fun q ↦ if q < 602 then 2 ^ (R.wR - 1) else 0 := by
    rw [R.cast_cst hR, pval_extend R.Wp (by norm_num : 602 ≤ 603)]; push_cast; rfl
  have hB1 : ((R.cg * (prodFieldSumOf xp k * R.cst 302 1) : ℕ) : ℤ) = zPack R.Wp 603 fun q ↦
      (R.cg : ℤ) * ((prodTerms k).map fun t ↦
        zConv 301 302 (fun i ↦ xv t.1 i + R.cf) (fun _ ↦ 1) q).sum := by
    rw [Nat.cast_mul, R.cast_prodField hR (a := fun p i ↦ xv p i + R.cf) hx, zPack_smul]
  have hB2 : ((R.cf * R.prodComboOnesOf cb k : ℕ) : ℤ) = zPack R.Wp 603 fun q ↦
      (R.cf : ℤ) * ((prodTerms k).map fun t ↦
        zConv 301 302 (fun _ ↦ 1) (fun j ↦ gv t.2 j + R.cg) q).sum := by
    rw [Nat.cast_mul, R.cast_prodComboOnes hR (b := fun g j ↦ gv g j + R.cg) hg, zPack_smul]
  have hB3 : ((((onlyTerms k).length * R.cF) * (R.cst L0 1 * 2 ^ (R.sF + R.Wp * onlyOff k)) : ℕ) :
      ℤ) = zPack R.Wp 603 fun q ↦ ((onlyTerms k).length * R.cF : ℤ) * (2 ^ R.sF *
        (if onlyOff k ≤ q ∧ q - onlyOff k < L0 then 1 else 0)) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [R.cast_cst hR, mul_comm (zPack R.Wp L0 _) _, R.cast_shift hL, zPack_smul]
    push_cast
    rfl
  have key : ((Nat.add (Nat.add (prodSumOf xp cb k) (R.onlyRowOf fs k))
      (Nat.add (Nat.mul ((prodTerms k).length * R.cf * R.cg)
        (Nat.mul (R.cst 301 1) (R.cst 302 1))) (R.cst 602 (2 ^ (R.wR - 1)))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul R.cg (Nat.mul (prodFieldSumOf xp k) (R.cst 302 1)))
        (Nat.mul R.cf (R.prodComboOnesOf cb k)))
        (Nat.mul ((onlyTerms k).length * R.cF)
          (Nat.mul (R.cst (fLen ((onlyTerms k).headD 0)) 1) (2 ^ (R.sF + R.Wp * onlyOff k))))
            : ℕ) : ℤ) = zPack R.Wp 603 (R.resTarget xv gv Fv k) := by
    simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add]
    rw [hA1, hA2, hA3, hA4, hB1, hB2, hB3]
    simp only [zPack_add, zPack_sub]
    refine zPack_congr fun q _ ↦ ?_
    unfold resTarget
    have hz : ((prodTerms k).map fun t ↦ zConv 301 302 (fun i ↦ xv t.1 i + R.cf)
          (fun j ↦ gv t.2 j + R.cg) q).sum -
        (R.cg : ℤ) * ((prodTerms k).map fun t ↦
          zConv 301 302 (fun i ↦ xv t.1 i + R.cf) (fun _ ↦ 1) q).sum -
        (R.cf : ℤ) * ((prodTerms k).map fun t ↦
          zConv 301 302 (fun _ ↦ 1) (fun j ↦ gv t.2 j + R.cg) q).sum +
        ((prodTerms k).length * R.cf * R.cg : ℤ) * zConv 301 302 (fun _ ↦ 1) (fun _ ↦ 1) q =
        ((prodTerms k).map fun t ↦ zConv 301 302 (xv t.1) (gv t.2) q).sum := by
      rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, show
        ((prodTerms k).length * R.cf * R.cg : ℤ) *
          zConv 301 302 (fun _ ↦ 1) (fun _ ↦ 1) q = (prodTerms k).length *
            ((R.cf : ℤ) * R.cg * zConv 301 302 (fun _ ↦ 1) (fun _ ↦ 1) q) by ring,
        ← sum_map_const_eq, sum_map_sub_sum_map, sum_map_sub_sum_map, ← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left fun t _ ↦ by
        rw [← zconv_biased 301 302 (xv t.1) (gv t.2) R.cf R.cg q])
    have ho : (if onlyOff k ≤ q ∧ q - onlyOff k < L0 then
          ((onlyTerms k).map fun p ↦ Fv p (q - onlyOff k) + R.cF).sum else 0) -
        ((onlyTerms k).length * R.cF : ℤ) * (if onlyOff k ≤ q ∧ q - onlyOff k < L0 then 1 else 0) =
        ((onlyTerms k).map fun p ↦
          if onlyOff k ≤ q ∧ q - onlyOff k < fLen p then Fv p (q - onlyOff k) else 0).sum := by
      have hcond : ∀ p ∈ onlyTerms k, (onlyOff k ≤ q ∧ q - onlyOff k < fLen p) ↔
          (onlyOff k ≤ q ∧ q - onlyOff k < L0) := fun p hp ↦ by rw [(honly p hp).1]
      split_ifs with h
      · rw [List.sum_map_add, sum_map_const_eq, mul_one]
        have : ((onlyTerms k).map fun p ↦ Fv p (q - onlyOff k)) = ((onlyTerms k).map fun p ↦
            if onlyOff k ≤ q ∧ q - onlyOff k < fLen p then Fv p (q - onlyOff k) else 0) :=
          List.map_congr_left fun p hp ↦ by rw [ite_eq_left ((hcond p hp).mpr h)]
        rw [this]; ring
      · rw [mul_zero, sub_zero]
        symm
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        rw [ite_eq_right fun h' ↦ h ((hcond p hp).mp h')]
    linear_combination hz + 2 ^ R.sF * ho
  have hge := pval_nonneg (w := R.Wp) hpos
  rw [← key] at hge
  unfold resRowOf
  rw [Nat.sub_eq, Nat.cast_sub (by exact_mod_cast (sub_nonneg.mp hge)), key]

/-- **The residual rows.** With rounded field rows within `cf` and combinations within `cg` of
their offsets, and field-only series within `cF`, slot `q` of the residual row of the component
`k` is `resTarget`: the products, the field-only parts and the offset `2^(wR - 1)`. -/
theorem resRowOf_spec (hR : R.RParamSpec) (hF : R.FParamSpec) (hG : R.GParamSpec)
    (hO : R.OParamSpec) {xp : ℕ → Bool → ℕ} {fs cb : ℕ → ℕ} {k : ℕ} {xv gv Fv : ℕ → ℕ → ℤ}
    (hx : ∀ t ∈ prodTerms k, xp t.1 (Nat.beq k 2) < 2 ^ (R.Wp * 301) ∧
      ∀ i < 301, (slot R.Wp i (xp t.1 (Nat.beq k 2)) : ℤ) = xv t.1 i + R.cf)
    (hg : ∀ t ∈ prodTerms k, cb t.2 < 2 ^ (R.Wp * 302) ∧
      ∀ j < 302, (slot R.Wp j (cb t.2) : ℤ) = gv t.2 j + R.cg)
    (hf : ∀ p ∈ onlyTerms k, fs p < 2 ^ (R.Wp * (fLen p + 1)) ∧
      ∀ i < fLen p, (slot R.Wp (i + 1) (fs p) : ℤ) = Fv p i + slotBias R.K.W)
    (hxb : ∀ t ∈ prodTerms k, ∀ i < 301, |xv t.1 i| ≤ R.cf)
    (hgb : ∀ t ∈ prodTerms k, ∀ j < 302, |gv t.2 j| ≤ R.cg)
    (hfb : ∀ p ∈ onlyTerms k, ∀ i < fLen p, |Fv p i| ≤ R.cF) :
    R.resRowOf xp fs cb k < 2 ^ (R.Wp * 603) ∧
      ∀ q < 603, (slot R.Wp q (R.resRowOf xp fs cb k) : ℤ) = R.resTarget xv gv Fv k q := by
  obtain ⟨hlen, honly⟩ := onlyTerms_spec (k := k)
  have hx' : ∀ t ∈ prodTerms k, (xp t.1 (Nat.beq k 2) : ℤ) =
      zPack R.Wp 301 fun i ↦ xv t.1 i + R.cf := fun t ht ↦ cast_of_slots (hx t ht).1 (hx t ht).2
  have hg' : ∀ t ∈ prodTerms k, (cb t.2 : ℤ) = zPack R.Wp 302 fun j ↦ gv t.2 j + R.cg :=
    fun t ht ↦ cast_of_slots (hg t ht).1 (hg t ht).2
  have hf' : ∀ p ∈ onlyTerms k, (R.onlyFOf (fs p) p : ℤ) =
      zPack R.Wp (fLen ((onlyTerms k).headD 0)) fun i ↦ Fv p i + R.cF := fun p hp ↦ by
    rw [← (honly p hp).1]
    exact (R.onlyFOf_spec hR hO (hf p hp).1 (hf p hp).2 (hfb p hp)).2
  have hprod : ∀ q, |((prodTerms k).map fun t ↦ zConv 301 302 (xv t.1) (gv t.2) q).sum| ≤
      6 * (301 * (R.cf * R.cg)) := by
    intro q
    refine (abs_sum_map_le _ _ fun t ht ↦ abs_zconv_le (hxb t ht) (hgb t ht) (by positivity)
      (by positivity) q).trans ?_
    have : ((prodTerms k).length : ℤ) ≤ 6 := by exact_mod_cast prodTerms_length_le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have honlyb : ∀ q, |((onlyTerms k).map fun p ↦
      if onlyOff k ≤ q ∧ q - onlyOff k < fLen p then Fv p (q - onlyOff k) else 0).sum| ≤
      2 * R.cF := by
    intro q
    refine (abs_sum_map_le (M := (R.cF : ℤ)) _ _ fun p hp ↦ ?_).trans ?_
    · split_ifs with h
      · exact hfb p hp _ h.2
      · simp
    · have : ((onlyTerms k).length : ℤ) ≤ 2 := by exact_mod_cast hlen
      exact mul_le_mul_of_nonneg_right this (by positivity)
  have hT : ∀ q < 603, 0 ≤ R.resTarget xv gv Fv k q ∧ R.resTarget xv gv Fv k q < 2 ^ R.Wp := by
    intro q hq
    unfold resTarget
    have h1 := abs_le.mp (hprod q)
    have h2 := abs_le.mp (honlyb q)
    rw [hF.cf, hG.cg] at h1
    rw [hO.cF] at h2
    rw [hO.sF, hO.wR, hR.Wp]
    push_cast at h1 h2 ⊢
    by_cases h602 : q < 602
    · rw [ite_eq_left h602]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · have hq' : q = 602 := by omega
      subst hq'
      rw [ite_eq_right h602]
      have hz : ((prodTerms k).map fun t ↦ zConv 301 302 (xv t.1) (gv t.2) 602).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
          exact zconv_eq_zero_of_le (by norm_num)
      have ho : ((onlyTerms k).map fun p ↦ if onlyOff k ≤ 602 ∧ 602 - onlyOff k < fLen p then
          Fv p (602 - onlyOff k) else 0).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          rw [ite_eq_right (by have := (honly p hp).2; omega)]
      rw [hz, ho]
      norm_num
  have hc := R.cast_resRowOf hR hx' hg' hf' fun q hq ↦ (hT q hq).1
  exact slot_of_cast_eq_pval hT hc

/-! ### Residual rows at the pairing scale -/

/-- The rounding parameters of the residual rows at the pairing scale. -/
structure XParamSpec : Prop where
  /-- Residual coefficients are rounded to the pairing scale by division by `2^68`. -/
  kr : R.kr = 68
  /-- The packed residual rounding uses intermediate offset `2^76`. -/
  βr : R.βr = 2 ^ 76
  /-- Rounded residual coefficients are stored with offset `2^54`. -/
  cr : R.cr = 2 ^ 54
  /-- The guard keeps the rounded residual slots strictly below `2^56`. -/
  bXi : R.bXi = 56

/-- The residual row at the pairing scale: `⌊(T - 2^143 + 2^67) / 2^68⌋`. -/
def xiVal (T : ℕ → ℤ) (q : ℕ) : ℤ := (T q - 2 ^ 143 + 2 ^ 67) / 2 ^ 68

/-- A bounded row whose highest available slot is zero already fits in one fewer slot, including
zero-width and empty lower-window cases. -/
theorem lt_of_top_slot_zero {w n x : ℕ} (hx : x < 2 ^ (w * (n + 1))) (h : slot w n x = 0) :
    x < 2 ^ (w * n) := by
  have hpos : 0 < 2 ^ (w * n) := by positivity
  have hdiv : x / 2 ^ (w * n) = 0 := by
    rw [slot_eq, Nat.mod_eq_of_lt] at h
    · exact h
    · rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; rwa [show w + w * n = w * (n + 1) by ring]
  exact (Nat.div_eq_zero_iff_lt hpos).mp hdiv

/-- The odd-field swirl residual has 601 compact coefficients, while every other component selector
has 602, reflecting the swapped parity from the even-field layout. -/
theorem rLen_cases (k : ℕ) : (k = 2 ∧ rLen k = 601) ∨ (k ≠ 2 ∧ rLen k = 602) := by
  unfold rLen
  cases hb : Nat.beq k 2 with
  | true => left; exact ⟨Nat.eq_of_beq_eq_true hb, rfl⟩
  | false => right; exact ⟨Nat.ne_of_beq_eq_false hb, rfl⟩

/-- **The residual rows at the pairing scale.** From a residual row with slots `T` within `2^142`
of the offset `2^143` (the top one zero, and for the even component the last one the offset)
and passing guards, the slots of `resXiOf` are `xiVal T + cr`, below `2^bXi`. -/
theorem resXiOf_spec (hR : R.RParamSpec) (hO : R.OParamSpec) (hX : R.XParamSpec) {r k : ℕ}
    {T : ℕ → ℤ} (hr : r < 2 ^ (R.Wp * 603)) (hs : ∀ q < 603, (slot R.Wp q r : ℤ) = T q)
    (h602 : T 602 = 0) (hb : ∀ q < 602, |T q - 2 ^ 143| ≤ 2 ^ 142)
    (htop : k = 2 → T 601 = 2 ^ 143)
    (hguard : (Nat.ble (R.cst 602 (R.βr - R.cr)) (R.resXiRawOf r) &&
      R.slotsBelow (rLen k) R.bXi (R.resXiOf r k)) = true) :
    R.resXiOf r k < 2 ^ (R.Wp * rLen k) ∧ ∀ q < rLen k,
      (slot R.Wp q (R.resXiOf r k) : ℤ) = xiVal T q + R.cr ∧
        slot R.Wp q (R.resXiOf r k) < 2 ^ R.bXi := by
  have hW : 0 < R.Wp := by rw [hR.Wp]; norm_num
  rw [Bool.and_eq_true, Nat.ble_eq] at hguard
  obtain ⟨hle, hsb⟩ := hguard
  have hsb' : ∀ q < rLen k, slot R.Wp q (R.resXiOf r k) < 2 ^ R.bXi := fun q hq ↦
    allSlots_lt_of_guardMask (by unfold slotsBelow at hsb; simpa using hsb) hq
  have hr602 : r < 2 ^ (R.Wp * 602) :=
    lt_of_top_slot_zero hr (by have := hs 602 (by norm_num); rw [h602] at this; exact_mod_cast this)
  -- the raw rounded row
  have hy : ∀ l < 602, slot R.Wp l r < 2 ^ R.wR := by
    intro l hl
    have h1 := abs_le.mp (hb l hl)
    rw [hO.wR]
    have : (slot R.Wp l r : ℤ) < 2 ^ 144 := by rw [hs l (by omega)]; linarith [h1.2]
    exact_mod_cast this
  have hraw : ∀ l < 602, (slot R.Wp l (R.resXiRawOf r) : ℤ) = xiVal T l + R.βr := by
    intro l hl
    unfold resXiRawOf
    rw [slot_packedRoundComb (by rw [hO.wR]; norm_num) (by rw [hX.kr]; norm_num)
      (by rw [hX.kr, hR.Wp]; norm_num) (fun c hc ↦ by
        rw [List.mem_singleton] at hc; subst hc; exact hr602)
      (fun c hc l hl ↦ by rw [List.mem_singleton] at hc; subst hc; exact hy l hl)
      (by change (1 + 0) * 2 ^ (R.wR - 1) ≤ R.βr * 2 ^ R.kr; rw [hO.wR, hX.βr, hX.kr]; norm_num)
      (by change 2 ^ (R.kr - 1) + R.βr * 2 ^ R.kr + (1 + 0) * 2 ^ R.wR < 2 ^ R.Wp
          rw [hO.wR, hX.βr, hX.kr, hR.Wp]; norm_num) hl]
    simp only [combValueN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hs l (by omega), xiVal, hO.wR, hX.kr]
    push_cast
    ring_nf
  have hrawlt : R.resXiRawOf r < 2 ^ (R.Wp * 602) :=
    ResidualKernel.packedRoundComb_lt _ _ _ _ _ _ hW
  have hcb : R.βr - R.cr + 2 ^ R.bXi < 2 ^ R.Wp := by
    rw [hX.βr, hX.cr, hX.bXi, hR.Wp]; norm_num
  have hcβ : R.cr ≤ R.βr := by rw [hX.cr, hX.βr]; norm_num
  -- every slot of the raw row is at least the offset
  have hall : ∀ q < 602, R.βr - R.cr ≤ slot R.Wp q (R.resXiRawOf r) := by
    rcases rLen_cases k with ⟨rfl, hlen⟩ | ⟨hk, hlen⟩
    · have hlow := le_slot_of_sub_mod (n := 601) hW hcb (by norm_num) hrawlt
        (by
          have h1 := hraw 601 (by norm_num)
          rw [xiVal, htop rfl, show (2 : ℤ) ^ 143 - 2 ^ 143 + 2 ^ 67 = 2 ^ 67 by ring,
            show (2 : ℤ) ^ 67 / 2 ^ 68 = 0 by norm_num, zero_add] at h1
          have : ((R.βr - R.cr : ℕ) : ℤ) ≤ slot R.Wp 601 (R.resXiRawOf r) := by
            rw [h1, Nat.cast_sub hcβ]; linarith [Int.natCast_nonneg R.cr]
          exact_mod_cast this)
        hle (fun q hq ↦ by
          have := hsb' q (by rw [hlen]; exact hq)
          unfold resXiOf at this
          rw [hlen] at this
          exact this)
      intro q hq
      by_cases h601 : q = 601
      · subst h601
        have h1 := hraw 601 (by norm_num)
        rw [xiVal, htop rfl, show (2 : ℤ) ^ 143 - 2 ^ 143 + 2 ^ 67 = 2 ^ 67 by ring,
          show (2 : ℤ) ^ 67 / 2 ^ 68 = 0 by norm_num, zero_add] at h1
        have : ((R.βr - R.cr : ℕ) : ℤ) ≤ slot R.Wp 601 (R.resXiRawOf r) := by
          rw [h1, Nat.cast_sub hcβ]; linarith [Int.natCast_nonneg R.cr]
        exact_mod_cast this
      · exact hlow q (by omega)
    · refine le_slot_of_sub_slotsBelow hW hcb.le hrawlt hle fun q hq ↦ ?_
      have := hsb' q (by rw [hlen]; exact hq)
      unfold resXiOf at this
      rw [hlen] at this
      change slot R.Wp q ((R.resXiRawOf r - constSlots R.Wp 602 (R.βr - R.cr)) %
        2 ^ (R.Wp * 602)) < _ at this
      rwa [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hrawlt)] at this
  have hsub := slot_sub_constSlots hW hrawlt hall
  have hslots : ∀ q < rLen k, (slot R.Wp q (R.resXiOf r k) : ℤ) = xiVal T q + R.cr := by
    intro q hq
    have hq' : q < 602 := by rcases rLen_cases k with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    unfold resXiOf cst
    rw [Nat.sub_eq]
    change (slot R.Wp q ((R.resXiRawOf r - constSlots R.Wp 602 (R.βr - R.cr)) %
      2 ^ (R.Wp * rLen k)) : ℤ) = _
    rw [slot_mod_two_pow hq, hsub,
      slot_packed_eq (fun l _ ↦ lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt _ _ _)), ite_eq_left hq',
      Nat.cast_sub (hall q hq'), hraw q hq', Nat.cast_sub hcβ]
    ring
  refine ⟨Nat.mod_lt _ (by positivity), fun q hq ↦ ⟨hslots q hq, hsb' q hq⟩⟩

/-! ### Applied rows -/

/-- Each rounded odd-residual moment numerator is at most its scale `2^40`, including the
zero-denominator case of natural division. -/
theorem momentNat_le (k : ℕ) : momentNat k ≤ 2 ^ 40 := by
  unfold momentNat
  change (2 * 2 ^ 40 + (4 * k ^ 2 - 1)) / (2 * (4 * k ^ 2 - 1)) ≤ 2 ^ 40
  rcases Nat.eq_zero_or_pos (4 * k ^ 2 - 1) with h | h
  · rw [h]; simp
  · have hk : 3 ≤ 4 * k ^ 2 - 1 := by
      have : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at h
        · exact hk
      have : 4 ≤ 4 * k ^ 2 := by nlinarith
      omega
    exact Nat.div_le_of_le_mul (by nlinarith)

/-- Every centered moment-kernel entry is at most `2^40`; the center is zero and the off-center
entries are rounded moment numerators. -/
theorem momentEntry_le (q s : ℕ) : momentEntry q s ≤ 2 ^ 40 := by
  unfold momentEntry
  simp only
  cases Nat.blt 0 _
  · exact Nat.zero_le _
  · exact momentNat_le _

/-- A window sum of the kernel is at most its whole sum. -/
theorem window_sum_le (q : ℕ) (n : ℕ → ℕ) {v : ℕ} (hv : v < q) :
    ∑ u ∈ range q, n (v + (q - 1) - u) ≤ ∑ s ∈ range (2 * q - 1), n s := by
  have hinj : Set.InjOn (fun u ↦ v + (q - 1) - u) (range q : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    simp only at hab
    omega
  rw [← sum_image (f := n) (fun a ha b hb h ↦ hinj ha hb h)]
  refine sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
  rw [mem_range] at hu ⊢
  omega

/-- **The applied rows.** A row with slots `c + y` (`|y| < 2^56`) applied by the packed kernel
`momentRow W q` with the constant row `momentCst` has the slots
`d + c0 y_v - ∑_u n_{v + q - 1 - u} y_u`, when the kernel sums to less than `2^40`,
`c0 = 2^40` and `d = 2^97`. -/
theorem slot_laurentApply_moment {W q c Y : ℕ} {y : ℕ → ℤ} (hW : W = 168)
    (hq' : 2 * q - 1 ≤ 1203) (hc : c ≤ 2 ^ 55)
    (hsum : ∑ s ∈ range (2 * q - 1), momentEntry q s < 2 ^ 40)
    (hY : Y < 2 ^ (W * q)) (hys : ∀ t < q, (slot W t Y : ℤ) = y t + c)
    (hyb : ∀ t < q, |y t| < 2 ^ 56) :
    laurentApply W q (2 ^ 40) (momentRow W q) (momentCst W q (2 ^ 40) (momentRow W q) c (2 ^ 97))
        Y < 2 ^ (W * q) ∧
      ∀ v < q, (slot W v (laurentApply W q (2 ^ 40) (momentRow W q)
        (momentCst W q (2 ^ 40) (momentRow W q) c (2 ^ 97)) Y) : ℤ) =
        2 ^ 97 + 2 ^ 40 * y v - ∑ u ∈ range q, (momentEntry q (v + (q - 1) - u) : ℤ) * y u := by
  have hW0 : 0 < W := by rw [hW]; norm_num
  set n := momentEntry q
  set yn : ℕ → ℕ := fun t ↦ slot W t Y
  have hyn : ∀ t < q, yn t ≤ 2 ^ 57 := fun t ht ↦ by
    have h1 := hys t ht
    have h2 := abs_lt.mp (hyb t ht)
    have : (yn t : ℤ) ≤ 2 ^ 57 := by
      simp only [yn]; rw [h1]; have : (c : ℤ) ≤ 2 ^ 55 := by exact_mod_cast hc
      linarith
    exact_mod_cast this
  have hnb : ∀ s < 2 * q - 1, n s ≤ 2 ^ 40 := fun s _ ↦ momentEntry_le q s
  have hWfit : (2 * q - 1) * 2 ^ 40 * 2 ^ 57 < 2 ^ W := by
    rw [hW]; calc (2 * q - 1) * 2 ^ 40 * 2 ^ 57 ≤ 1203 * 2 ^ 40 * 2 ^ 57 := by gcongr
      _ < 2 ^ 168 := by norm_num
  have hYp : Y = packSlots W q yn := (packSlots_slot hY).symm
  -- the constant row
  have hcwin : laurentWindow W q (momentRow W q) (constSlots W q c) =
      packSlots W q fun v ↦ ∑ u ∈ range q, n (v + (q - 1) - u) * c := by
    rw [momentRow, constSlots_eq hW0]
    exact laurentWindow_eq hnb (fun _ _ ↦ hc) (by
      calc (2 * q - 1) * 2 ^ 40 * 2 ^ 55 ≤ (2 * q - 1) * 2 ^ 40 * 2 ^ 57 := by gcongr; omega
        _ < 2 ^ W := hWfit)
  have hcst : momentCst W q (2 ^ 40) (momentRow W q) c (2 ^ 97) =
      packSlots W q fun v ↦ 2 ^ 97 + ∑ u ∈ range q, n (v + (q - 1) - u) * c - 2 ^ 40 * c := by
    unfold momentCst
    rw [Nat.add_eq, Nat.sub_eq, hcwin, constSlots_eq hW0, constSlots_eq hW0, packSlots_add,
      packSlots_sub]
    intro v _
    have : 2 ^ 40 * c ≤ 2 ^ 97 := by
      calc 2 ^ 40 * c ≤ 2 ^ 40 * 2 ^ 55 := by gcongr
        _ ≤ 2 ^ 97 := by norm_num
    omega
  have hwinsum : ∀ v < q, (∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ)) < 2 ^ 40 := fun v hv ↦ by
    have := (window_sum_le q n hv).trans_lt hsum
    exact_mod_cast this
  have hle : ∀ v < q, ∑ u ∈ range q, n (v + (q - 1) - u) * yn u ≤
      2 ^ 40 * yn v + (2 ^ 97 + ∑ u ∈ range q, n (v + (q - 1) - u) * c - 2 ^ 40 * c) := by
    intro v hv
    have hc40 : 2 ^ 40 * c ≤ 2 ^ 97 + ∑ u ∈ range q, n (v + (q - 1) - u) * c := by
      have : 2 ^ 40 * c ≤ 2 ^ 97 := by
        calc 2 ^ 40 * c ≤ 2 ^ 40 * 2 ^ 55 := by gcongr
          _ ≤ 2 ^ 97 := by norm_num
      omega
    have key : (∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u) ≤ 2 ^ 40 * y v + 2 ^ 97 := by
      have h1 : |∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u| ≤
          (∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ)) * 2 ^ 56 := by
        rw [sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu ↦ ?_)
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hyb u (mem_range.mp hu)).le (Int.natCast_nonneg _)
      have h2 := abs_lt.mp (hyb v hv)
      have h3 := hwinsum v hv
      have h4 : (∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ)) * 2 ^ 56 ≤ 2 ^ 40 * 2 ^ 56 := by
        nlinarith
      linarith [(abs_le.mp h1).2]
    have e1 : ((∑ u ∈ range q, n (v + (q - 1) - u) * yn u : ℕ) : ℤ) =
        ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u +
          c * ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) := by
      push_cast
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u hu ↦ by
        simp only [yn]; rw [hys u (mem_range.mp hu)]; ring
    have : ((∑ u ∈ range q, n (v + (q - 1) - u) * yn u : ℕ) : ℤ) ≤
        ((2 ^ 40 * yn v + (2 ^ 97 + ∑ u ∈ range q, n (v + (q - 1) - u) * c - 2 ^ 40 * c) : ℕ) :
          ℤ) := by
      rw [e1, Nat.cast_add, Nat.cast_sub hc40]
      push_cast
      simp only [yn]
      rw [hys v hv, ← sum_mul]
      linarith
    exact_mod_cast this
  have happ := laurentApply_eq (W := W) (q := q) (a := 2 ^ 40) (b := 2 ^ 57) (c0 := 2 ^ 40)
    (n := n) (y := yn) hnb hyn hWfit hle
  have hval : ∀ v < q, ((2 ^ 40 * yn v + (2 ^ 97 + ∑ u ∈ range q, n (v + (q - 1) - u) * c -
      2 ^ 40 * c) - ∑ u ∈ range q, n (v + (q - 1) - u) * yn u : ℕ) : ℤ) =
      2 ^ 97 + 2 ^ 40 * y v - ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u := by
    intro v hv
    have hc40 : 2 ^ 40 * c ≤ 2 ^ 97 + ∑ u ∈ range q, n (v + (q - 1) - u) * c := by
      have : 2 ^ 40 * c ≤ 2 ^ 97 := by
        calc 2 ^ 40 * c ≤ 2 ^ 40 * 2 ^ 55 := by gcongr
          _ ≤ 2 ^ 97 := by norm_num
      omega
    rw [Nat.cast_sub (hle v hv), Nat.cast_add, Nat.cast_sub hc40]
    push_cast
    simp only [yn]
    rw [hys v hv]
    have : ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * (slot W u Y : ℤ) =
        ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u +
          c * ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u hu ↦ by rw [hys u (mem_range.mp hu)]; ring
    rw [this, ← sum_mul]
    ring
  have hrange : ∀ v < q, 2 ^ 97 + 2 ^ 40 * y v - ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u <
      2 ^ W := by
    intro v hv
    have h1 : |∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u| ≤
        (∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ)) * 2 ^ 56 := by
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu ↦ ?_)
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hyb u (mem_range.mp hu)).le (Int.natCast_nonneg _)
    have h2 := abs_lt.mp (hyb v hv)
    have h3 := hwinsum v hv
    have h4 : (∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ)) * 2 ^ 56 ≤ 2 ^ 40 * 2 ^ 56 := by
      nlinarith
    rw [hW]
    linarith [(abs_le.mp h1).1]
  rw [hcst, hYp, show momentRow W q = packSlots W (2 * q - 1) n from rfl, happ]
  have hlt : ∀ v < q, 2 ^ 40 * yn v + (2 ^ 97 + ∑ u ∈ range q, n (v + (q - 1) - u) * c -
      2 ^ 40 * c) - ∑ u ∈ range q, n (v + (q - 1) - u) * yn u < 2 ^ W := fun v hv ↦ by
    have := hrange v hv
    rw [← hval v hv] at this
    exact_mod_cast this
  refine ⟨packSlots_lt hlt, fun v hv ↦ ?_⟩
  rw [slot_packed_eq hlt, ite_eq_left hv, hval v hv]

/-! ### Reduced pressure rows -/

/-- The rounding parameters of the reduced pressure rows. -/
structure PRParamSpec : Prop where
  /-- Reduced pressure series are rounded to the pairing scale by division by `2^52`. -/
  kp : R.kp = 52
  /-- The packed reduced-pressure rounding uses intermediate offset `2^108`. -/
  βp : R.βp = 2 ^ 108
  /-- Rounded reduced-pressure coefficients are stored with offset `2^55`. -/
  cp : R.cp = 2 ^ 55

/-- The coefficient `t` of a reduced pressure row rounded to the pairing scale. -/
def yVal (fs t : ℕ) : ℤ := ((slot R.Wp (t + 1) fs : ℤ) - slotBias R.K.W + 2 ^ 51) / 2 ^ 52

/-- **The reduced pressure rows.** With the spread series within `2^106` of the bias, the slots
of `pressYOf` are `yVal + cp`. -/
theorem slot_pressYOf (hR : R.RParamSpec) (hP : R.PRParamSpec) {fs : ℕ}
    (hfs : fs < 2 ^ (R.Wp * 301))
    (hslot : ∀ l < 301, |(slot R.Wp l fs : ℤ) - slotBias R.K.W| ≤ 2 ^ 106) :
    R.pressYOf fs < 2 ^ (R.Wp * 300) ∧
      ∀ t < 300, (slot R.Wp t (R.pressYOf fs) : ℤ) = R.yVal fs t + R.cp := by
  have hb : (slotBias R.K.W : ℤ) = 2 ^ 159 := by rw [hR.W, slotBias_succ 159]; norm_num
  have hy : ∀ l < 301, slot R.Wp l fs < 2 ^ R.K.W := by
    intro l hl
    have h := abs_le.mp (hslot l hl)
    rw [hb] at h
    have : (slot R.Wp l fs : ℤ) < 2 ^ 160 := by linarith [h.2]
    rw [hR.W]; exact_mod_cast this
  have h := slot_roundRow_sub (W := R.Wp) (w := R.K.W) (m := 301) (k := R.kp) (β := R.βp)
    (c := R.cp) (by rw [hR.W]; norm_num) (by rw [hP.kp]; norm_num)
    (by rw [hP.kp, hR.Wp]; norm_num) hfs hy (by rw [hR.W, hP.βp, hP.kp]; norm_num)
    (by rw [hR.W, hP.βp, hP.kp, hR.Wp]; norm_num) (by rw [hP.cp, hP.βp]; norm_num)
    (fun l hl ↦ by
      have h1 := abs_le.mp (hslot l hl)
      rw [hb] at h1
      rw [hP.kp, hP.cp, hR.W, abs_le]
      push_cast
      constructor
      · rw [Int.le_ediv_iff_mul_le (by norm_num)]; linarith [h1.1]
      · exact (Int.ediv_le_iff_le_mul (by norm_num)).mpr (by linarith [h1.2]))
  obtain ⟨hlt, hs⟩ := h
  set X := packedRoundComb R.Wp R.K.W 301 R.kp R.βp [(1, 0, fs)] - constSlots R.Wp 301 (R.βp - R.cp)
  have hshift : R.pressYOf fs = X >>> R.Wp := rfl
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [hshift, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    rwa [show R.Wp * 300 + R.Wp = R.Wp * 301 by ring]
  · rw [hshift, Nat.shiftRight_eq_div_pow, show 2 ^ R.Wp = 2 ^ (R.Wp * 1) by rw [Nat.mul_one],
      slot_div_two_pow, hs (t + 1) (by omega), yVal, hP.kp, hR.W, slotBias_succ 159]
    push_cast
    rfl

/-- The row of the reduced pressure coefficients `y` in the slots `151` to `450` of a row of
`602` slots, the offset `cp` elsewhere. -/
theorem slot_pressYwOf (hR : R.RParamSpec) (hP : R.PRParamSpec) {y : ℕ}
    (hy : y < 2 ^ (R.Wp * 300)) {t : ℕ} (ht : t < 602) :
    slot R.Wp t (R.pressYwOf y) = if 151 ≤ t ∧ t < 451 then slot R.Wp (t - 151) y else R.cp := by
  have hW : 0 < R.Wp := by rw [hR.Wp]; norm_num
  have hcp : R.cp < 2 ^ R.Wp := by rw [hP.cp, hR.Wp]; norm_num
  have e : R.pressYwOf y = R.cst 151 R.cp +
      (y + R.cst 151 R.cp * 2 ^ (R.Wp * 300)) * 2 ^ (R.Wp * 151) := by
    unfold pressYwOf
    rw [show R.Wp * 451 = R.Wp * 300 + R.Wp * 151 by ring, pow_add]
    simp only [Nat.add_eq, Nat.mul_eq]
    ring
  rw [e]
  unfold cst
  rw [slot_add_mul_pow (constSlots_lt hW hcp)]
  by_cases h1 : t < 151
  · rw [ite_eq_left h1, ite_eq_right (by omega)]; exact slot_constSlots hW hcp h1
  · rw [ite_eq_right h1, slot_add_mul_pow hy]
    by_cases h2 : t - 151 < 300
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
      exact slot_constSlots hW hcp (by omega)

/-- A 300-coefficient pressure row widened by 151 bias slots on each side fits in 602 product slots,
matching the odd radial/polar residual layout. -/
theorem pressYwOf_lt (hR : R.RParamSpec) (hP : R.PRParamSpec) {y : ℕ}
    (hy : y < 2 ^ (R.Wp * 300)) : R.pressYwOf y < 2 ^ (R.Wp * 602) := by
  have hcp : R.cp < 2 ^ R.Wp := by rw [hP.cp, hR.Wp]; norm_num
  have hW : 0 < R.Wp := by rw [hR.Wp]; norm_num
  have e : R.pressYwOf y = R.cst 151 R.cp +
      (y + R.cst 151 R.cp * 2 ^ (R.Wp * 300)) * 2 ^ (R.Wp * 151) := by
    unfold pressYwOf
    rw [show R.Wp * 451 = R.Wp * 300 + R.Wp * 151 by ring, pow_add]
    simp only [Nat.add_eq, Nat.mul_eq]
    ring
  have hc := constSlots_lt (n := 151) hW hcp
  rw [e, show R.Wp * 602 = R.Wp * 151 + R.Wp * 451 by ring]
  unfold cst
  exact lt_two_pow_add_mul hc (by
    rw [show R.Wp * 451 = R.Wp * 300 + R.Wp * 151 by ring]
    exact lt_two_pow_add_mul hy hc)

/-! ### Pairings -/

/-- **The pairing of two rows.** For rows with slots `c + ξ_t` (at most `A`) and `d + u_v` (at
most `B`), `gramN` is `∑_t ξ_t u_{q-1-t} + 2^(Wo-2)` when that sum is at most `2^(Wo-2)` in
absolute value. -/
theorem cast_gramN {q c d A B X U : ℕ} {ξ u : ℕ → ℤ}
    (hX : X < 2 ^ (R.Wp * q)) (hU : U < 2 ^ (R.Wp * q))
    (hξ : ∀ t < q, (slot R.Wp t X : ℤ) = c + ξ t) (hu : ∀ v < q, (slot R.Wp v U : ℤ) = d + u v)
    (hA : ∀ t < q, slot R.Wp t X ≤ A) (hB : ∀ v < q, slot R.Wp v U ≤ B)
    (hW : q * A * B < 2 ^ R.Wp) (hWA : q * A * 1 < 2 ^ R.Wp) (hWB : q * B * 1 < 2 ^ R.Wp)
    (hs : |∑ t ∈ range q, ξ t * u (q - 1 - t)| ≤ 2 ^ (R.Wo - 2)) :
    (R.gramN q c d X U : ℤ) = ∑ t ∈ range q, ξ t * u (q - 1 - t) + 2 ^ (R.Wo - 2) := by
  have hval := laurentGramValue_eq (W := R.Wp) (q := q) (c := c) (d := d) (A := A) (B := B)
    (x := fun t ↦ slot R.Wp t X) (u' := fun v ↦ slot R.Wp v U) ξ u hA hB hW hWA hWB hξ hu
  rw [packSlots_slot hX, packSlots_slot hU] at hval
  unfold laurentGramValue at hval
  unfold gramN
  have hnn : 0 ≤ ((laurentPairSlot R.Wp q X U : ℕ) : ℤ) + q * c * d + 2 ^ (R.Wo - 2) -
      (d * laurentRowSum R.Wp q X + c * laurentRowSum R.Wp q U : ℕ) := by
    push_cast; linarith [(abs_le.mp hs).1]
  rw [Nat.sub_eq, Nat.cast_sub (by
    have : ((d * laurentRowSum R.Wp q X + c * laurentRowSum R.Wp q U : ℕ) : ℤ) ≤
        ((laurentPairSlot R.Wp q X U + q * c * d + 2 ^ (R.Wo - 2) : ℕ) : ℤ) := by
      push_cast at hnn ⊢; linarith
    exact_mod_cast this)]
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  linarith

/-- The width of the packed pairings. -/
structure WParamSpec : Prop where
  /-- Packed residual and pressure pairings use slots of width 168. -/
  Wo : R.Wo = 168

/-- The velocity pairing from the three component pairings. -/
theorem cast_velPairOf (hW : R.WParamSpec) {xi u : ℕ → ℕ} {G : ℕ → ℤ}
    (hG : ∀ k < 3, (R.gramN (rLen k) R.cr R.dR (xi k) (u k) : ℤ) = G k + 2 ^ (R.Wo - 2))
    (hb : ∀ k < 3, |G k| ≤ 2 ^ 163) :
    (R.velPairOf xi u : ℤ) = G 0 - G 1 - G 2 + 2 ^ (R.Wo - 2) := by
  have h0 := hG 0 (by norm_num); have h1 := hG 1 (by norm_num); have h2 := hG 2 (by norm_num)
  change (R.gramN 602 R.cr R.dR (xi 0) (u 0) : ℤ) = _ at h0
  change (R.gramN 602 R.cr R.dR (xi 1) (u 1) : ℤ) = _ at h1
  change (R.gramN 601 R.cr R.dR (xi 2) (u 2) : ℤ) = _ at h2
  have b0 := abs_le.mp (hb 0 (by norm_num)); have b1 := abs_le.mp (hb 1 (by norm_num))
  have b2 := abs_le.mp (hb 2 (by norm_num))
  unfold velPairOf
  rw [Nat.sub_eq, Nat.add_eq, Nat.add_eq]
  rw [hW.Wo] at h0 h1 h2 ⊢
  rw [Nat.cast_sub (by
    have : ((R.gramN 602 R.cr R.dR (xi 1) (u 1) + R.gramN 601 R.cr R.dR (xi 2) (u 2) : ℕ) : ℤ) ≤
        ((R.gramN 602 R.cr R.dR (xi 0) (u 0) + 2 ^ (168 - 1) : ℕ) : ℤ) := by
      push_cast; rw [h0, h1, h2]; norm_num; linarith
    exact_mod_cast this)]
  push_cast
  rw [h0, h1, h2]
  norm_num
  ring

/-- The pressure pairing from the two component pairings. -/
theorem cast_pressPairOf (hW : R.WParamSpec) {y v : ℕ → ℕ} {G : ℕ → ℤ}
    (hG : ∀ k < 2, (R.gramN 300 R.cp R.dP (y k) (v k) : ℤ) = G k + 2 ^ (R.Wo - 2))
    (hb : ∀ k < 2, |G k| ≤ 2 ^ 163) :
    (R.pressPairOf y v : ℤ) = G 0 - G 1 + 2 ^ (R.Wo - 2) := by
  have h0 := hG 0 (by norm_num); have h1 := hG 1 (by norm_num)
  have b0 := abs_le.mp (hb 0 (by norm_num)); have b1 := abs_le.mp (hb 1 (by norm_num))
  unfold pressPairOf
  rw [Nat.sub_eq, Nat.add_eq]
  rw [hW.Wo] at h0 h1 ⊢
  rw [Nat.cast_sub (by
    have : ((R.gramN 300 R.cp R.dP (y 1) (v 1) : ℕ) : ℤ) ≤
        ((R.gramN 300 R.cp R.dP (y 0) (v 0) + 2 ^ (168 - 2) : ℕ) : ℤ) := by
      push_cast; rw [h0, h1]; norm_num; linarith
    exact_mod_cast this)]
  push_cast
  rw [h0, h1]
  ring

/-- The mixed pairing from the two component pairings. -/
theorem cast_mixPairOf (hW : R.WParamSpec) {xi vw : ℕ → ℕ} {G : ℕ → ℤ}
    (hG : ∀ k < 2, (R.gramN 602 R.cr R.dM (xi k) (vw k) : ℤ) = G k + 2 ^ (R.Wo - 2))
    (hb : ∀ k < 2, |G k| ≤ 2 ^ 163) :
    (R.mixPairOf xi vw : ℤ) = G 0 - G 1 + 2 ^ (R.Wo - 2) := by
  have h0 := hG 0 (by norm_num); have h1 := hG 1 (by norm_num)
  have b0 := abs_le.mp (hb 0 (by norm_num)); have b1 := abs_le.mp (hb 1 (by norm_num))
  unfold mixPairOf
  rw [Nat.sub_eq, Nat.add_eq]
  rw [hW.Wo] at h0 h1 ⊢
  rw [Nat.cast_sub (by
    have : ((R.gramN 602 R.cr R.dM (xi 1) (vw 1) : ℕ) : ℤ) ≤
        ((R.gramN 602 R.cr R.dM (xi 0) (vw 0) + 2 ^ (168 - 2) : ℕ) : ℤ) := by
      push_cast; rw [h0, h1]; norm_num; linarith
    exact_mod_cast this)]
  push_cast
  rw [h0, h1]
  ring

/-- The slots of a packed list of values below `2^w`. -/
theorem slot_packNats {w : ℕ} {vs : List ℕ} (hvs : ∀ x ∈ vs, x < 2 ^ w) (i : ℕ) :
    slot w i (packNats w vs) = vs.getD i 0 := by
  induction vs generalizing i with
  | nil =>
    change slot w i 0 = 0
    rw [slot_eq]; simp
  | cons x vs ih =>
    have hx := hvs x List.mem_cons_self
    change slot w i (x + packNats w vs <<< w) = _
    rw [Nat.shiftLeft_eq, show 2 ^ w = 2 ^ (w * 1) by rw [Nat.mul_one],
      slot_add_mul_pow (by rwa [Nat.mul_one])]
    rcases i with _ | i
    · rw [ite_eq_left (by norm_num), slot_of_lt hx]; simp
    · rw [ite_eq_right (by omega), show i + 1 - 1 = i by omega,
        ih (fun y hy ↦ hvs y (List.mem_cons_of_mem _ hy)) i]
      rfl

end ResidualRows

end NavierStokes.Nonuniqueness.Determinant
