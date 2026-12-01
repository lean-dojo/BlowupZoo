/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.QRowsSound
public import CAS.Numerics.PackedSpread

/-!
# The coefficient matrices checked row by row

The matrix `qMatrix64 s rev` holds the `300 · 150` grid numerators of entry `s`, rounded from
`2 ^ (-128)` to `2 ^ (-64)`, coefficient `(m, n)` at the slot `302 n + 300 - m` of width `128`
(`qMatrix64_eq`). Building it entry by entry in the kernel costs a few primitive operations per
entry; the check here costs a few operations on whole numbers per radial row.

* `litRow L i` moves the slots `302 n + i` of a literal `L` to the slots `n` of width
  `38656 = 302 · 128` (`litRow_eq`), so row `m` of the matrix is `litRow L (300 - m)`.
* `spreadRow w rev x` moves the `150` slots of width `w` of the grid row `x` to the same slots
  (reversed when `rev`) by one product and one mask (`spreadRow_eq`): the product of `x` with
  `∑_{j < 150} 2 ^ ((38656 ∓ w) j)` holds `150` copies of `x` that do not overlap, and slot `k`
  of width `38656` meets slot `k` (or `149 - k`) of copy `k` (or `149 - k`, after a shift).
* `rowCheck` rounds all slots at once, by adding `2 ^ 63` and keeping the bits from `64` on with
  one mask, and compares with the literal row by one equality (`rowCheck_spec`).

With the size of `L` and its empty slots `302 n` and `302 n + 301` (`qEdgeOk`), the checks of the
ten blocks of thirty rows give the literal (`qMatrixLit_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- Every `f k` with `k < n` is `true`. -/
def qAll (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ ↦ Bool) true (fun k acc ↦ acc && f k) n

/-- The mask of the slots `0, …, 149` of width `38656`, `128` bits each. -/
def colMask : ℕ := constSlots 38656 150 (Nat.sub (Nat.pow 2 128) 1)

/-- The bias `2 ^ 127` in the slots `0, …, 149` of width `38656`. -/
def biasRow : ℕ := constSlots 38656 150 (Nat.pow 2 127)

/-- Half a unit of `2 ^ 64` in the slots `0, …, 149` of width `38656`. -/
def roundHalf : ℕ := constSlots 38656 150 (Nat.pow 2 63)

/-- The bits `64, …, w` of the slots `0, …, 149` of width `38656`. -/
def roundMask (w : ℕ) : ℕ :=
  constSlots 38656 150 (Nat.shiftLeft (Nat.sub (Nat.pow 2 (Nat.sub w 63)) 1) 64)

/-- The change of bias `(2 ^ 127 - 2 ^ (w - 65)) 2 ^ 64` in the slots of width `38656`. -/
def roundBias (w : ℕ) : ℕ :=
  constSlots 38656 150 (Nat.shiftLeft (Nat.sub (Nat.pow 2 127) (Nat.pow 2 (Nat.sub w 65))) 64)

/-- The mask of the low `w` bits of the slots `0, …, 149` of width `38656`. -/
def rowMask (w : ℕ) : ℕ := constSlots 38656 150 (Nat.sub (Nat.pow 2 w) 1)

/-- The slots `302 n + i` (`n < 150`) of width `128` of `L` at the slots `n` of width `38656`. -/
def litRow (L i : ℕ) : ℕ := Nat.land (Nat.shiftRight L (Nat.mul 128 i)) colMask

/-- The slots `k < 150` of width `w` of `x` at the slots `k` (`149 - k` when `rev`) of width
`38656`. -/
def spreadRow (w : ℕ) (rev : Bool) (x : ℕ) : ℕ :=
  Nat.land (bif rev then Nat.shiftRight (Nat.mul x (constSlots (Nat.add 38656 w) 150 1))
      (Nat.mul 149 w)
    else Nat.mul x (constSlots (Nat.sub 38656 w) 150 1)) (rowMask w)

/-- The row check: `x` has `150` slots of width `w`, and slot `k` of `E` is slot `k` of `x`
(`149 - k` when `rev`) as a signed entry rounded from `2 ^ (-128)` to `2 ^ (-64)`, biased by
`2 ^ 127`. -/
def rowCheck (w : ℕ) (rev : Bool) (x E : ℕ) : Bool :=
  Nat.beq (Nat.shiftRight x (Nat.mul 150 w)) 0 &&
    Nat.beq (Nat.add (Nat.land (Nat.add (spreadRow w rev x) roundHalf) (roundMask w))
      (roundBias w)) (Nat.shiftLeft E 64)

/-- The rows `30 b + j` (`j < 30`) of a matrix literal against the grid shard `leaf` of width
`w`. -/
def qBlockOk (rev : Bool) (L b w : ℕ) (leaf : Binary64WordTree 30) : Bool :=
  Nat.ble 65 w && Nat.ble w 192 && qAll 30 fun j ↦
    rowCheck w rev (leaf.getNat j) (litRow L (Nat.sub 300 (Nat.add (Nat.mul 30 b) j)))

/-- The size of a matrix literal and its empty slots `302 n` and `302 n + 301`. -/
def qEdgeOk (L : ℕ) : Bool :=
  Nat.beq (Nat.shiftRight L 5798400) 0 && Nat.beq (litRow L 0) biasRow &&
    Nat.beq (litRow L 301) biasRow

/-! ### Soundness -/

/-- A passing recursive row conjunction supplies the Boolean check at every index below its length,
including the vacuous empty range. -/
theorem qAll_eq_true {n : ℕ} {f : ℕ → Bool} (h : qAll n f = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h' : (qAll n f && f n) = true := h
    rw [Bool.and_eq_true] at h'
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h'.1 k hk
    · exact h'.2

/-- For a fitting repeated digit and positive slot width, bit lookup is periodic inside the packed
length and zero above it. -/
theorem testBit_constSlots {W : ℕ} (hW : 0 < W) {c : ℕ} (hc : c < 2 ^ W) (N i : ℕ) :
    (constSlots W N c).testBit i = (decide (i < W * N) && c.testBit (i % W)) := by
  rw [constSlots_eq hW]
  exact testBit_packSlots (fun _ _ ↦ hc) i

/-- Multiplying a fitting digit by a row of ones replicates that digit in disjoint slots; bit lookup
reads the corresponding bit of the original digit. -/
theorem testBit_mul_constSlots_one {D : ℕ} (hD : 0 < D) {x : ℕ} (hx : x < 2 ^ D) (N i : ℕ) :
    (x * constSlots D N 1).testBit i = (decide (i < D * N) && x.testBit (i % D)) := by
  rw [constSlots_eq hD, mul_packSlots]
  simp only [mul_one]
  exact testBit_packSlots (fun _ _ ↦ hx) i

/-- A decomposition with remainder below the stride recovers both quotient and remainder, as needed
to locate a bit inside its replicated slot. -/
theorem div_mod_of_eq {D p k r : ℕ} (hp : p = D * k + r) (hr : r < D) :
    p / D = k ∧ p % D = r := by
  have hD : 0 < D := by omega
  subst hp
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hr, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- An address whose quotient lies below the slot count and whose remainder fits the stride lies
inside the packed row. -/
theorem lt_mul_of_div {D p k r N : ℕ} (hp : p = D * k + r) (hr : r < D) (hk : k < N) :
    p < D * N := by
  subst hp
  calc D * k + r < D * k + D := by omega
    _ = D * (k + 1) := by ring
    _ ≤ D * N := Nat.mul_le_mul_left _ hk

/-- An all-ones mask of at most `W` bits fits strictly below `2^W`, including the zero-width mask.
-/
theorem two_pow_sub_one_lt {w W : ℕ} (h : w ≤ W) : 2 ^ w - 1 < 2 ^ W :=
  (Nat.sub_lt (Nat.two_pow_pos w) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) h)

/-- **Spreading a grid row.** -/
theorem spreadRow_eq {w : ℕ} (hw : 0 < w) (hw' : 151 * w ≤ 38656) (rev : Bool) {x : ℕ}
    (hx : x < 2 ^ (150 * w)) :
    spreadRow w rev x = packSlots 38656 150 fun k ↦ slot w (bif rev then 149 - k else k) x := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [testBit_packSlots (fun k _ ↦ (slot_lt w _ x).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by omega))), testBit_slot]
  unfold spreadRow rowMask
  simp only [Nat.land_eq, Nat.shiftRight_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq,
    Nat.pow_eq]
  rw [Nat.testBit_and, testBit_constSlots (by norm_num) (two_pow_sub_one_lt (by omega)),
    Nat.testBit_two_pow_sub_one]
  set k := p / 38656 with hk
  set r := p % 38656 with hr
  have hp : p = 38656 * k + r := (Nat.div_add_mod p 38656).symm
  by_cases hk150 : k < 150
  · have hpN : p < 38656 * 150 := by omega
    by_cases hrw : r < w
    · simp only [hpN, hrw, decide_true, Bool.and_true, Bool.true_and]
      have hwk : w * k ≤ w * 149 := Nat.mul_le_mul_left _ (by omega)
      cases rev
      · simp only [Bool.cond_false]
        have hx' : x < 2 ^ (38656 - w) := hx.trans_le (Nat.pow_le_pow_right (by norm_num)
          (by omega))
        rw [testBit_mul_constSlots_one (by omega) hx']
        have e1 : (38656 - w) * k = 38656 * k - w * k := Nat.sub_mul _ _ _
        have e2 : w * k ≤ 38656 * k := Nat.mul_le_mul_right _ (by omega)
        have hp' : p = (38656 - w) * k + (w * k + r) := by omega
        have hlt : w * k + r < 38656 - w := by omega
        obtain ⟨-, hmod⟩ := div_mod_of_eq hp' hlt
        rw [hmod, decide_eq_true (lt_mul_of_div hp' hlt hk150), Bool.true_and]
      · simp only [Bool.cond_true, Nat.testBit_shiftRight]
        have hx' : x < 2 ^ (38656 + w) := hx.trans_le (Nat.pow_le_pow_right (by norm_num)
          (by omega))
        rw [testBit_mul_constSlots_one (by omega) hx']
        have e1 : w * (149 - k) = w * 149 - w * k := Nat.mul_sub _ _ _
        have e2 : (38656 + w) * k = 38656 * k + w * k := Nat.add_mul _ _ _
        have hp' : 149 * w + p = (38656 + w) * k + (w * (149 - k) + r) := by
          rw [e1, e2]; omega
        have hlt : w * (149 - k) + r < 38656 + w := by rw [e1]; omega
        obtain ⟨-, hmod⟩ := div_mod_of_eq hp' hlt
        rw [hmod, decide_eq_true (lt_mul_of_div hp' hlt hk150), Bool.true_and]
    · simp only [hrw, decide_false, Bool.and_false, Bool.false_and]
  · have hpN : ¬p < 38656 * 150 := by omega
    simp only [hpN, decide_false, Bool.and_false, Bool.false_and]

/-- **The rows of a matrix literal.** -/
theorem litRow_eq (L : ℕ) (i : ℕ) :
    litRow L i = packSlots 38656 150 fun k ↦ slot 128 (302 * k + i) L := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [testBit_packSlots (fun k _ ↦ (slot_lt 128 _ L).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by norm_num))), testBit_slot]
  unfold litRow colMask
  simp only [Nat.land_eq, Nat.shiftRight_eq, Nat.sub_eq, Nat.mul_eq, Nat.pow_eq]
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    testBit_constSlots (by norm_num) (two_pow_sub_one_lt (by norm_num)),
    Nat.testBit_two_pow_sub_one]
  have e : 128 * (302 * (p / 38656) + i) + p % 38656 = 128 * i + p := by omega
  rw [e]
  cases L.testBit (128 * i + p) <;> cases decide (p < 38656 * 150) <;>
    cases decide (p % 38656 < 128) <;> rfl

/-- For a value fitting the masked range, keeping the indicated bits above bit 63 is exactly
clearing its lowest 64 bits. -/
theorem land_shiftLeft_mask {a v : ℕ} (ha : a < 2 ^ (v + 64)) :
    (a &&& (2 ^ v - 1) <<< 64) = a / 2 ^ 64 * 2 ^ 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases h1 : 64 ≤ j
  · rw [show j - 64 + 64 = j by omega]
    by_cases h2 : j - 64 < v
    · simp [h1, h2]
    · have : a.testBit j = false :=
        Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h1, h2, this]
  · simp [h1]

/-- If shifting an integer right by `n` bits gives zero, the original integer occupies fewer than `n
+ 1` bits, equivalently it is below `2^n`. -/
theorem lt_of_shiftRight_beq {x n : ℕ} (h : Nat.beq (Nat.shiftRight x n) 0 = true) :
    x < 2 ^ n := by
  have h0 : x / 2 ^ n = 0 := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq']; exact Nat.eq_of_beq_eq_true h
  have := Nat.div_add_mod x (2 ^ n)
  rw [h0, Nat.mul_zero, Nat.zero_add] at this
  rw [← this]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

/-- **The row check.** Slot `k` of a literal row is the rounded slot `k` (or `149 - k`) of the
grid row, both biased. -/
theorem rowCheck_spec {w : ℕ} (hw : 65 ≤ w) (hw' : w ≤ 192) {rev : Bool} {x E : ℕ}
    {e : ℕ → ℕ} (hE : E = packSlots 38656 150 e) (he : ∀ k < 150, e k < 2 ^ 128)
    (h : rowCheck w rev x E = true) :
    x < 2 ^ (150 * w) ∧ ∀ k < 150, e k + 2 ^ (w - 65) =
      (slot w (bif rev then 149 - k else k) x + 2 ^ 63) / 2 ^ 64 + 2 ^ 127 := by
  unfold rowCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hx : x < 2 ^ (150 * w) := lt_of_shiftRight_beq h1
  refine ⟨hx, ?_⟩
  have hfw : ∀ k, slot w (bif rev then 149 - k else k) x < 2 ^ w := fun k ↦ slot_lt w _ x
  have hsp := spreadRow_eq (by omega) (by omega) rev hx
  have h2' := Nat.eq_of_beq_eq_true h2
  simp only [Nat.add_eq, Nat.shiftLeft_eq'] at h2'
  have hhalf : roundHalf = packSlots 38656 150 fun _ ↦ 2 ^ 63 := constSlots_eq (by norm_num) _ _
  have hmask : roundMask w = packSlots 38656 150 fun _ ↦ (2 ^ (w - 63) - 1) <<< 64 :=
    constSlots_eq (by norm_num) _ _
  have hbias : roundBias w = packSlots 38656 150 fun _ ↦ (2 ^ 127 - 2 ^ (w - 65)) <<< 64 :=
    constSlots_eq (by norm_num) _ _
  have hfh : ∀ k, slot w (bif rev then 149 - k else k) x + 2 ^ 63 < 2 ^ (w - 63 + 64) := by
    intro k
    have : 2 ^ (w - 63 + 64) = 2 ^ w * 2 := by
      rw [show w - 63 + 64 = w + 1 by omega, pow_succ]
    have h63 : 2 ^ 63 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hfw k
    omega
  have hmask_lt : (2 ^ (w - 63) - 1) <<< 64 < 2 ^ 38656 := by
    rw [Nat.shiftLeft_eq]
    have h : (2 ^ (w - 63) - 1) * 2 ^ 64 < 2 ^ (w - 63 + 64) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (by positivity)
    exact h.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [hsp, hhalf, hmask, hbias, packSlots_add,
    land_packSlots (fun k _ ↦ (hfh k).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (fun _ _ ↦ hmask_lt), packSlots_add, hE] at h2'
  simp only [Nat.land_eq] at h2'
  simp only [land_shiftLeft_mask (hfh _)] at h2'
  simp only [Nat.shiftLeft_eq] at h2'
  rw [Nat.mul_comm (packSlots _ _ _), mul_packSlots] at h2'
  intro k hk
  have hs := congrArg (slot 38656 k) h2'
  have hb1 : (2 ^ 127 - 2 ^ (w - 65)) * 2 ^ 64 ≤ 2 ^ 191 := by
    rw [show (191 : ℕ) = 127 + 64 from rfl, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hb2 : ∀ j, (slot w (bif rev then 149 - j else j) x + 2 ^ 63) / 2 ^ 64 * 2 ^ 64 ≤
      2 ^ 193 := fun j ↦
    ((Nat.div_mul_le_self _ _).trans (hfh j).le).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h193 : (2 : ℕ) ^ 193 + 2 ^ 191 < 2 ^ 38656 :=
    (show (2 : ℕ) ^ 193 + 2 ^ 191 < 2 ^ 194 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h192 : (2 : ℕ) ^ 64 * 2 ^ 128 < 2 ^ 38656 := by
    rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
  rw [slot_packed_eq (fun j _ ↦ (Nat.add_le_add (hb2 j) hb1).trans_lt h193),
    slot_packed_eq (fun j hj ↦ (Nat.mul_lt_mul_of_pos_left (he j hj) (by positivity)).trans h192),
    ite_eq_left hk, ite_eq_left hk] at hs
  rw [← Nat.add_mul, Nat.mul_comm (2 ^ 64)] at hs
  have hs' := Nat.eq_of_mul_eq_mul_right (by positivity) hs
  have hle : 2 ^ (w - 65) ≤ 2 ^ 127 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- At positive width, the signed-slot bias is the top bit `2^(w-1)`. -/
theorem slotBias_eq_pow {w : ℕ} (hw : 1 ≤ w) : slotBias w = 2 ^ (w - 1) := by
  have := slotBias_succ (w - 1)
  rwa [Nat.sub_add_cancel hw] at this

/-- A literal slot against its rounded grid slot, as signed entries. -/
theorem zShift_signed_of_row {w F e : ℕ} (hw : 65 ≤ w)
    (h : e + 2 ^ (w - 65) = (F + 2 ^ 63) / 2 ^ 64 + 2 ^ 127) :
    (e : ℤ) - 2 ^ 127 = zShift 64 ((F : ℤ) - 2 ^ (w - 1)) := by
  rw [zShift_eq]
  have h1 : (2 : ℤ) ^ (w - 1) = 2 ^ (w - 65) * 2 ^ 64 := by
    rw [← pow_add]; congr 1; omega
  have h2 : (F : ℤ) - 2 ^ (w - 1) + 2 ^ (64 - 1) =
      ((F : ℤ) + 2 ^ 63) + (-(2 : ℤ) ^ (w - 65)) * 2 ^ 64 := by
    rw [h1]; norm_num; ring
  rw [h2, Int.add_mul_ediv_right _ _ (by positivity)]
  have h3 : ((F : ℤ) + 2 ^ 63) / 2 ^ 64 = (((F + 2 ^ 63) / 2 ^ 64 : ℕ) : ℤ) := by
    push_cast; rfl
  have h4 : (e : ℤ) + 2 ^ (w - 65) = (((F + 2 ^ 63) / 2 ^ 64 : ℕ) : ℤ) + 2 ^ 127 := by
    exact_mod_cast h
  rw [h3]
  linarith

/-- If an extracted matrix row is the bias row, each of its 150 width-128 coefficient positions
encodes signed zero. -/
theorem slot_litRow_biasRow {L i k : ℕ} (hk : k < 150) (h : litRow L i = biasRow) :
    slot 128 (302 * k + i) L = 2 ^ 127 := by
  have hs := congrArg (slot 38656 k) h
  rw [litRow_eq, slot_packed_eq (fun j _ ↦ (slot_lt 128 _ L).trans_le
      (pow_le_pow_right₀ (by norm_num) (by norm_num))), ite_eq_left hk, biasRow,
    constSlots_eq (by norm_num), slot_packed_eq (fun j _ ↦ (show Nat.pow 2 127 < 2 ^ 128 by
      norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by norm_num))), ite_eq_left hk] at hs
  exact hs

/-- **The matrix literal.** The edge check and the checks of the ten blocks of thirty rows give
the matrix `qMatrix64 s rev` plus the bias. -/
theorem qMatrixLit_eq (s : Fin 6) (rev : Bool) {L : ℕ} (h0 : qEdgeOk L = true)
    (hb : ∀ b < 10, qBlockOk rev L b (gridWidth s b) (gridLeaf s b) = true) :
    (L : ℤ) = qMatrix64 s rev + zBias 128 45300 := by
  unfold qEdgeOk at h0
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨hsz, hl0⟩, hl301⟩ := h0
  have hL : L < 2 ^ (128 * 45300) := lt_of_shiftRight_beq hsz
  have h128 : slotBias 128 = 2 ^ 127 := slotBias_succ 127
  have hslot : ∀ q < 45300, signedSlot 128 q L = qMatrixCoeff s rev q := by
    intro q hq
    have hk : q / 302 < 150 := by omega
    have hq' : 302 * (q / 302) + q % 302 = q := Nat.div_add_mod q 302
    unfold signedSlot qMatrixCoeff
    rw [h128]
    by_cases hedge : q % 302 = 0 ∨ q % 302 = 301
    · rw [ite_eq_right (by omega)]
      have h127 : slot 128 q L = 2 ^ 127 := by
        rw [← hq']
        rcases hedge with h | h
        · rw [h]; exact slot_litRow_biasRow hk (Nat.eq_of_beq_eq_true hl0)
        · rw [h]; exact slot_litRow_biasRow hk (Nat.eq_of_beq_eq_true hl301)
      rw [h127]
      norm_num
    · rw [ite_eq_left ⟨by omega, by omega, hk⟩]
      have hm : 300 - q % 302 < 300 := by omega
      have hbl := hb ((300 - q % 302) / 30) (by omega)
      unfold qBlockOk at hbl
      simp only [Bool.and_eq_true] at hbl
      obtain ⟨⟨hw1, hw2⟩, hall⟩ := hbl
      have hw1' := Nat.le_of_ble_eq_true hw1
      have hw2' := Nat.le_of_ble_eq_true hw2
      have hj := qAll_eq_true hall ((300 - q % 302) % 30) (Nat.mod_lt _ (by norm_num))
      have hidx : Nat.sub 300 (Nat.add (Nat.mul 30 ((300 - q % 302) / 30))
          ((300 - q % 302) % 30)) = q % 302 := by
        simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq]; omega
      rw [hidx] at hj
      obtain ⟨-, hspec⟩ := rowCheck_spec hw1' hw2' (litRow_eq L _) (fun _ _ ↦ slot_lt 128 _ L) hj
      have h1 := hspec _ hk
      rw [hq'] at h1
      have hz := zShift_signed_of_row hw1' h1
      rw [Nat.cast_pow, Nat.cast_ofNat, hz]
      have hc : qCol rev (q / 302) = bif rev then 149 - q / 302 else q / 302 := by
        cases rev <;> rfl
      have hck : qCol rev (q / 302) < 150 := by
        rw [hc]; cases rev <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
      unfold qRound qNum
      rw [dite_eq_left ⟨hm, hck⟩, compensationNumerator_eq_signedSlot]
      simp only
      rw [← hc]
      unfold signedSlot
      rw [slotBias_eq_pow (by omega)]
      push_cast
      rfl
  rw [qMatrix64_eq, zPack, zBias_eq (by norm_num), ← sum_add_distrib, cast_eq_sum_signedSlot hL]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [hslot q (mem_range.mp hq), h128]
  push_cast
  ring

end NavierStokes.Nonuniqueness.Ball
