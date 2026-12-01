/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.PackedLaurent
public import CAS.Numerics.PairChecks

/-!
# A kernel test of a stored weighted Gram matrix of packed rows

## Motivation

Two families of packed rows `A l`, `B l'` hold signed integers `x_l(b)`, `y_{l'}(b)` at `q`
nodes `b`, and `Ω b` are natural weights. A stored matrix is meant to hold the Gram entries
`∑_b Ω_b x_l(b) y_{l'}(b)` divided by `2^s` and rounded. How does the kernel test the stored
matrix without `q` multiplications of small numbers for every entry?

## The idea

One multiplication of two large numbers gives a dot product: if `X` has the slots `x_t` and `Y`
the slots `y_{q-1-t}`, the middle slot of `X · Y` is `∑_t x_t y_t`
(`slot_mul_middle_eq_sum`). So the row `A l` is rewritten once with the slots `Ω_b u_l(b)`, for
the natural slots `u = x + β` of the row (`weightedSlots`), and the row `B l'` once with its
slots in the reverse order (`reversedSlots`). The signed Gram entry is then
`P - β (S_x + S_y) + β² S₀` with the product `P`, the two products `S_x`, `S_y` with the row of
ones and with the row of the weights, and the sum `S₀` of the weights
(`sum_weight_mul_signedSlot_mul_signedSlot`). The test compares natural numbers: with the stored
slot `g` of bias `γ`, the entry is within `2^(s-1)` of `2^s (g - γ)` when
`β (S_x + S_y) + 2^s g ≤ P + β² S₀ + 2^s γ + 2^(s-1) ≤ β (S_x + S_y) + 2^s g + 2^s`.

The kernel keeps the value of a term inside one declaration, so a test of a whole matrix builds
each rewritten row once and then does one large multiplication for each entry.

## Main results

* `weightedSlots`, `reversedSlots`, `middleSlot` (definitions) and
  `middleSlot_weightedSlots_reversedSlots` (scope: all widths `w`, all numbers `q` of nodes, all
  weights below a bound `ω`, all `W` with `q (ω 2^w) 2^w < 2^W`): the middle slot is
  `∑_b Ω_b u(b) v(b)` for the natural slots `u`, `v` of the two rows.
* `sum_weight_mul_signedSlot_mul_signedSlot` (all rows, all weights): the signed Gram entry from
  the four natural sums.
* `weightedGramEntryCheck`, `abs_sub_le_of_weightedGramEntryCheck` (all widths, all shifts
  `s ≥ 1`): a stored slot that passes the test is within `2^(s-1)` of the entry over `2^s`.
* `weightedGramCheck`, `weightedGramCheck_spec` (all sizes `n`, all column ranges): a range of
  columns of a stored matrix that passes the test consists of rows of `n` slots, with entries
  of at most `e` and within `2^(s-1)` of the Gram entries over `2^s`.

## Relations

`slot_mul_middle_eq_sum` (`CAS/Numerics/PackedLaurent.lean`) is the product step; `natAll`,
`natAll_spec`, `natAll_range_spec` (`MatrixPositivity.lean`, `PairChecks.lean`) are the loops.
`slot_mul_eq_sum_biased` (`PackedRowMaps.lean`) is the same product step for two rows that are
stored with a bias and in the right orders already; here the rows are rewritten by the test
itself, and a weight multiplies each node. Used for the stored angular Gram matrices of the
gradient rows of the even inverse fields
(`NavierStokes/Nonuniqueness/ExactCert/TrialGram/GradColumnChecks.lean`).

## What stays open

Nothing.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-! ### The rewritten rows -/

/-- The row whose slot `b` of width `W` is `Ω b` times slot `b` of width `w` of `A`, for
`b < q`. -/
def weightedSlots (w W q : ℕ) (Ω : ℕ → ℕ) (A : ℕ) : ℕ :=
  packSlots W q fun b ↦ Nat.mul (Ω b) (slot w b A)

/-- The row whose slot `t` of width `W` is slot `q - 1 - t` of width `w` of `B`, for `t < q`. -/
def reversedSlots (w W q : ℕ) (B : ℕ) : ℕ :=
  packSlots W q fun t ↦ slot w (Nat.sub (Nat.sub q 1) t) B

/-- Slot `q - 1` of width `W` of the product of two numbers: for two rows of `q` slots it is the
dot product of the first with the reverse of the second, when no slot of the product
overflows. -/
def middleSlot (W q X Y : ℕ) : ℕ := slot W (Nat.sub q 1) (Nat.mul X Y)

/-- The middle slot of the product of two packed rows with slots at most `a` and `b`,
`q a b < 2^W`. -/
theorem middleSlot_packSlots {W q a b : ℕ} {x y : ℕ → ℕ} (hx : ∀ t < q, x t ≤ a)
    (hy : ∀ t < q, y t ≤ b) (hW : q * a * b < 2 ^ W) :
    middleSlot W q (packSlots W q x) (packSlots W q y) = ∑ t ∈ range q, x t * y (q - 1 - t) :=
  slot_mul_middle_eq_sum hx hy hW

variable {w W q ω : ℕ} {Ω : ℕ → ℕ}

/-- A weighted slot is at most `ω 2^w` when the weight is at most `ω`. -/
theorem mul_slot_le (hΩ : ∀ b < q, Ω b ≤ ω) (A : ℕ) {b : ℕ} (hb : b < q) :
    Ω b * slot w b A ≤ ω * 2 ^ w :=
  Nat.mul_le_mul (hΩ b hb) (slot_lt w b A).le

/-- **The weighted dot product of two rows by one multiplication.** For weights `Ω b ≤ ω` and
`q (ω 2^w) 2^w < 2^W`, the middle slot of the product of the weighted row of `A` and the
reversed row of `B` is `∑_{b < q} Ω_b u(b) v(b)` with the natural slots `u`, `v` of width `w`
of `A` and `B`. -/
theorem middleSlot_weightedSlots_reversedSlots (hΩ : ∀ b < q, Ω b ≤ ω)
    (hW : q * (ω * 2 ^ w) * 2 ^ w < 2 ^ W) (A B : ℕ) :
    middleSlot W q (weightedSlots w W q Ω A) (reversedSlots w W q B) =
      ∑ b ∈ range q, Ω b * slot w b A * slot w b B := by
  refine (middleSlot_packSlots (x := fun b ↦ Nat.mul (Ω b) (slot w b A))
    (y := fun t ↦ slot w (Nat.sub (Nat.sub q 1) t) B) (a := ω * 2 ^ w) (b := 2 ^ w)
    (fun t ht ↦ mul_slot_le hΩ A ht) (fun t _ ↦ (slot_lt w _ B).le) hW).trans ?_
  refine sum_congr rfl fun t ht ↦ ?_
  rw [mem_range] at ht
  change Ω t * slot w t A * slot w (q - 1 - (q - 1 - t)) B = _
  rw [show q - 1 - (q - 1 - t) = t by omega]

/-- The weighted sum of the slots of a row: the middle slot of the product of the weighted row
with the row of ones. -/
theorem middleSlot_weightedSlots_constSlots (hW0 : 0 < W) (hΩ : ∀ b < q, Ω b ≤ ω)
    (hW : q * (ω * 2 ^ w) * 2 ^ w < 2 ^ W) (A : ℕ) :
    middleSlot W q (weightedSlots w W q Ω A) (constSlots W q 1) =
      ∑ b ∈ range q, Ω b * slot w b A := by
  rw [constSlots_eq hW0]
  refine (middleSlot_packSlots (x := fun b ↦ Nat.mul (Ω b) (slot w b A)) (y := fun _ ↦ 1)
    (a := ω * 2 ^ w) (b := 2 ^ w) (fun t ht ↦ mul_slot_le hΩ A ht)
    (fun _ _ ↦ Nat.one_le_two_pow) hW).trans ?_
  exact sum_congr rfl fun t _ ↦ Nat.mul_one _

/-- The weighted sum of the slots of a row, the weights on the other side: the middle slot of
the product of the row of the weights with the reversed row. -/
theorem middleSlot_packSlots_reversedSlots (hΩ : ∀ b < q, Ω b ≤ ω)
    (hW : q * (ω * 2 ^ w) * 2 ^ w < 2 ^ W) (B : ℕ) :
    middleSlot W q (packSlots W q Ω) (reversedSlots w W q B) =
      ∑ b ∈ range q, Ω b * slot w b B := by
  refine (middleSlot_packSlots (x := Ω) (y := fun t ↦ slot w (Nat.sub (Nat.sub q 1) t) B)
    (a := ω * 2 ^ w) (b := 2 ^ w)
    (fun t ht ↦ (hΩ t ht).trans (Nat.le_mul_of_pos_right ω (Nat.two_pow_pos w)))
    (fun t _ ↦ (slot_lt w _ B).le) hW).trans ?_
  refine sum_congr rfl fun t ht ↦ ?_
  rw [mem_range] at ht
  change Ω t * slot w (q - 1 - (q - 1 - t)) B = _
  rw [show q - 1 - (q - 1 - t) = t by omega]

/-- **The signed weighted Gram entry from four natural sums.** With the natural slots `u`, `v`
of two rows and the bias `β` of the width, `∑_b Ω_b (u_b - β)(v_b - β) =
∑_b Ω_b u_b v_b - β (∑_b Ω_b u_b + ∑_b Ω_b v_b) + β² ∑_b Ω_b`. -/
theorem sum_weight_mul_signedSlot_mul_signedSlot (w q : ℕ) (Ω : ℕ → ℕ) (A B : ℕ) :
    ∑ b ∈ range q, (Ω b : ℤ) * (signedSlot w b A * signedSlot w b B) =
      ((∑ b ∈ range q, Ω b * slot w b A * slot w b B : ℕ) : ℤ) -
        slotBias w * (((∑ b ∈ range q, Ω b * slot w b A : ℕ) : ℤ) +
          ((∑ b ∈ range q, Ω b * slot w b B : ℕ) : ℤ)) +
        (slotBias w : ℤ) ^ 2 * ((∑ b ∈ range q, Ω b : ℕ) : ℤ) := by
  push_cast
  rw [mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  unfold signedSlot
  ring

/-! ### The test of one entry -/

/-- The left side of the test of an entry: `P + β² S₀ + 2^s γ + 2^(s-1)` with the middle slot
`P` of the product of the two rows, the sum `S₀` of the weights and the biases `β`, `γ` of the
widths `w`, `o`. -/
def weightedGramLeft (w W q s o wx ry S₀ : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (middleSlot W q wx ry) (Nat.mul (Nat.pow (slotBias w) 2) S₀))
    (Nat.mul (Nat.pow 2 s) (slotBias o))) (Nat.pow 2 (Nat.sub s 1))

/-- The right side of the test of an entry: `β (S_x + S_y) + 2^s g` with the middle slots of
the products with the row of ones and with the row `om` of the weights, and the stored slot
`g`. -/
def weightedGramRight (w W q s wx ry om g : ℕ) : ℕ :=
  Nat.add (Nat.mul (slotBias w) (Nat.add (middleSlot W q wx (constSlots W q 1))
    (middleSlot W q om ry))) (Nat.mul (Nat.pow 2 s) g)

/-- **The test of one stored entry**: `R ≤ L ≤ R + 2^s` for the two sides `weightedGramLeft`,
`weightedGramRight`, on natural numbers. -/
def weightedGramEntryCheck (w W q s o wx ry om S₀ g : ℕ) : Bool :=
  Nat.ble (weightedGramRight w W q s wx ry om g) (weightedGramLeft w W q s o wx ry S₀) &&
    Nat.ble (weightedGramLeft w W q s o wx ry S₀)
      (Nat.add (weightedGramRight w W q s wx ry om g) (Nat.pow 2 s))

/-- **A stored slot that passes the test is the rounded Gram entry.** For weights `Ω b ≤ ω`,
`q (ω 2^w) 2^w < 2^W` and `s ≥ 1`: if the test passes for the weighted row of `A`, the reversed
row of `B`, the row and the sum of the weights and a stored slot `g` of bias `slotBias o`, then
`∑_{b < q} Ω_b x(b) y(b)` is within `2^(s-1)` of `2^s (g - slotBias o)`, for the signed slots
`x`, `y` of width `w` of `A` and `B`. -/
theorem abs_sub_le_of_weightedGramEntryCheck {s o : ℕ} (hW0 : 0 < W) (hs : 1 ≤ s)
    (hΩ : ∀ b < q, Ω b ≤ ω) (hW : q * (ω * 2 ^ w) * 2 ^ w < 2 ^ W) {A B g : ℕ}
    (h : weightedGramEntryCheck w W q s o (weightedSlots w W q Ω A) (reversedSlots w W q B)
      (packSlots W q Ω) (natSum q Ω) g = true) :
    |∑ b ∈ range q, (Ω b : ℤ) * (signedSlot w b A * signedSlot w b B) -
      2 ^ s * ((g : ℤ) - slotBias o)| ≤ 2 ^ (s - 1) := by
  unfold weightedGramEntryCheck weightedGramLeft weightedGramRight at h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq,
    middleSlot_weightedSlots_reversedSlots hΩ hW, middleSlot_weightedSlots_constSlots hW0 hΩ hW,
    middleSlot_packSlots_reversedSlots hΩ hW, natSum_eq_sum] at h
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [sum_weight_mul_signedSlot_mul_signedSlot]
  have e2 : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  generalize (∑ b ∈ range q, Ω b * slot w b A * slot w b B) = P at h1 h2 ⊢
  generalize (∑ b ∈ range q, Ω b * slot w b A) = Sx at h1 h2 ⊢
  generalize (∑ b ∈ range q, Ω b * slot w b B) = Sy at h1 h2 ⊢
  generalize (∑ b ∈ range q, Ω b) = S₀ at h1 h2 ⊢
  zify at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-! ### The test of a matrix -/

/-- **The test of the columns `c₀, …, c₀ + cnt - 1` of a stored weighted Gram matrix.** Column
`l'` is the number `G l'`, a row of `n` slots of width `o` whose slot `n - 1 - l` holds the
entry `(l, l')` with the bias `slotBias o`. The test checks that `G l'` is below `2^(o n)`, that
every entry is at most `e` in absolute value and that it passes `weightedGramEntryCheck` for the
rows `A l`, `B l'` of `q` slots of width `w` and the weights `Ω`. -/
def weightedGramCheck (w W q s o n e : ℕ) (Ω : ℕ → ℕ) (A B G : ℕ → ℕ) (c₀ cnt : ℕ) : Bool :=
  natAll cnt fun t ↦
    Nat.blt (G (Nat.add c₀ t)) (Nat.pow 2 (Nat.mul o n)) &&
      natAll n fun l ↦
        weightedGramEntryCheck w W q s o (weightedSlots w W q Ω (A l))
            (reversedSlots w W q (B (Nat.add c₀ t))) (packSlots W q Ω) (natSum q Ω)
            (slot o (Nat.sub (Nat.sub n 1) l) (G (Nat.add c₀ t))) &&
          (Nat.ble (slotBias o) (Nat.add (slot o (Nat.sub (Nat.sub n 1) l) (G (Nat.add c₀ t))) e) &&
            Nat.ble (slot o (Nat.sub (Nat.sub n 1) l) (G (Nat.add c₀ t)))
              (Nat.add (slotBias o) e))

/-- **What the test of a range of columns proves.** For weights `Ω b ≤ ω`,
`q (ω 2^w) 2^w < 2^W` and `s ≥ 1`: if the test passes, then for every column `c₀ ≤ l' < c₀ + cnt`
and every `l < n` the column is a row of `n` slots of width `o`, the signed slot `n - 1 - l` is
at most `e` in absolute value, and `∑_{b < q} Ω_b x_l(b) y_{l'}(b)` is within `2^(s-1)` of
`2^s` times it. -/
theorem weightedGramCheck_spec {s o n e c₀ cnt : ℕ} {A B G : ℕ → ℕ} (hW0 : 0 < W) (hs : 1 ≤ s)
    (hΩ : ∀ b < q, Ω b ≤ ω) (hW : q * (ω * 2 ^ w) * 2 ^ w < 2 ^ W)
    (h : weightedGramCheck w W q s o n e Ω A B G c₀ cnt = true) {l l' : ℕ} (hl : l < n)
    (hl'₀ : c₀ ≤ l') (hl' : l' < c₀ + cnt) :
    G l' < 2 ^ (o * n) ∧ (signedSlot o (n - 1 - l) (G l')).natAbs ≤ e ∧
      |∑ b ∈ range q, (Ω b : ℤ) * (signedSlot w b (A l) * signedSlot w b (B l')) -
        2 ^ s * signedSlot o (n - 1 - l) (G l')| ≤ 2 ^ (s - 1) := by
  have hcol := natAll_range_spec (start := c₀) (count := cnt) (p := fun c ↦
    Nat.blt (G c) (Nat.pow 2 (Nat.mul o n)) &&
      natAll n fun l ↦
        weightedGramEntryCheck w W q s o (weightedSlots w W q Ω (A l))
            (reversedSlots w W q (B c)) (packSlots W q Ω) (natSum q Ω)
            (slot o (Nat.sub (Nat.sub n 1) l) (G c)) &&
          (Nat.ble (slotBias o) (Nat.add (slot o (Nat.sub (Nat.sub n 1) l) (G c)) e) &&
            Nat.ble (slot o (Nat.sub (Nat.sub n 1) l) (G c)) (Nat.add (slotBias o) e)))
    h hl'₀ hl'
  obtain ⟨hlt, hrows⟩ := Bool.and_eq_true_iff.mp hcol
  have hrow := natAll_spec hrows hl
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.sub_eq] at hrow
  obtain ⟨hentry, hlo, hhi⟩ := hrow
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.blt_eq, Nat.pow_eq, Nat.mul_eq] using hlt
  · unfold signedSlot
    omega
  · exact abs_sub_le_of_weightedGramEntryCheck hW0 hs hΩ hW hentry

end CAS.Numerics
