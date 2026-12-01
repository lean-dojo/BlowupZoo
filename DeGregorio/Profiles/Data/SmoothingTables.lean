/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.Binary64Words
public import CAS.Numerics.MatrixPositivity
public import CAS.Numerics.SlotBlocks
public meta import CAS.Numerics.Json
public meta import CAS.Numerics.SlotBlocks
public meta import CAS.Numerics.SlotWindows
public import CAS.Numerics.SlotWindows

/-!
# Packed tables of the smoothing replay

The replay of `Fine_profile.m` records, for each of the 63 final regions and each of the 31
smoothing stages, a window of consecutive binary64 words; `Smoothing/candidates.json` stores the
first node of every window, the offsets of the windows in one word column, and the words. Window
`t = 31 * region + k` holds stage `k` of `region`. Here every window is one natural literal of
64-bit slots (`windowWord t j` is word `j` of window `t`), and the 8001 original words of
`raw-profile.json` are one literal (`rawWord i` is word `i`).

`cellCheck a b c n` checks with natural-number operations that `n` is the binary64 word of
`(a / 4.0 + 0.5 * b) + 0.25 * c` with FloatLib's arithmetic (`cellCheck_sound`).
`transitionCheck t` runs it on every node of window `t + 1` against window `t`, and
`initialCheck t` compares window `t` with the original words. These checks read only the packed
literals; the replay theorems interpret them as statements about the smoothing computation.
-/

@[expose] public section

namespace DeGregorio.Profiles.ReplayTables

open FloatLib.Floats.Formats.BinaryInterchange CAS.Numerics
  CAS.Numerics.Binary64Word

/-- First absolute node of each recorded window, in blocks of 128 slots of 16 bits. -/
def startBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 16 128 (include_str "Smoothing/candidates.json") "starts" 1953

/-- Position of each recorded window in the word column, in blocks of 128 slots of 32 bits. -/
def offsetBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "Smoothing/candidates.json") "offsets" 1954

/-- The words of each recorded window, one literal of 64-bit slots per window. -/
def windowBlocks : ℕ → ℕ :=
  json_slot_windows% 64 (include_str "Smoothing/candidates.json") "words" "offsets" 1953

/-- The 8001 original words, as one literal of 64-bit slots. -/
def rawWords : ℕ := json_slot_array% 64 (include_str "raw-profile.json") "words" 8001

/-- First absolute node of window `t`, and zero past the last window. -/
def windowStart (t : ℕ) : ℕ := bif Nat.blt t 1953 then blockSlot 16 128 startBlocks t else 0

/-- Position of window `t` in the word column, for `t ≤ 1953`. -/
def windowOffset (t : ℕ) : ℕ := blockSlot 32 128 offsetBlocks t

/-- Number of words of window `t`, and zero past the last window. -/
def windowLength (t : ℕ) : ℕ :=
  bif Nat.blt t 1953 then Nat.sub (windowOffset (Nat.add t 1)) (windowOffset t) else 0

/-- Word `j` of window `t`. -/
def windowWord (t j : ℕ) : ℕ := slot 64 j (windowBlocks t)

/-- Word `i` of the original profile. -/
def rawWord (i : ℕ) : ℕ := slot 64 i rawWords

/-! ### One smoothing cell -/

/-- The word of `a / 4.0` for a zero or a normal word with exponent field at least three. -/
def quarterWord (a : ℕ) : ℕ :=
  bif Nat.beq (binary64ExponentField a) 0 then signedZero (signField a)
  else pack (signField a) (Nat.sub (binary64ExponentField a) 2) (fractionField a)

/-- The word of `0.5 * b`; the constant word decodes to `0.5`. -/
def halfWord (b : ℕ) : ℕ := mul 4602678819172646912 b

/-- The word of `0.25 * c`; the constant word decodes to `0.25`. -/
def quarterProductWord (c : ℕ) : ℕ := mul 4598175219545276416 c

/-- `n` is the word of `(a / 4.0 + 0.5 * b) + 0.25 * c`, every operation rounded to binary64,
for finite words with `a` zero or of exponent field at least three. -/
def generalCellCheck (a b c n : ℕ) : Bool :=
  !Nat.beq (binary64ExponentField a) 2047 &&
    (Nat.beq (binary64ExponentField a) 0 && Nat.beq (fractionField a) 0 ||
      Nat.ble 3 (binary64ExponentField a)) &&
    !Nat.beq (binary64ExponentField b) 2047 && !Nat.beq (binary64ExponentField c) 2047 &&
    !Nat.beq (binary64ExponentField (quarterWord a)) 2047 &&
    !Nat.beq (binary64ExponentField (halfWord b)) 2047 &&
    !Nat.beq (binary64ExponentField (quarterProductWord c)) 2047 &&
    !Nat.beq (binary64ExponentField (add (quarterWord a) (halfWord b))) 2047 &&
    Nat.beq (add (add (quarterWord a) (halfWord b)) (quarterProductWord c)) n

/-- Division of a zero word or of a normal word with exponent field at least three by `4.0`. -/
private theorem spec_div_four (a : ℕ) (h : Nat.beq (binary64ExponentField a) 2047 = false)
    (hq : (Nat.beq (binary64ExponentField a) 0 && Nat.beq (fractionField a) 0 ||
      Nat.ble 3 (binary64ExponentField a)) = true) :
    Model.Spec.div (Model.ofNatBits (fmt := FloatFormat.binary64) a)
        (Model.ofNatBits 0x4010000000000000) = Model.ofNatBits (quarterWord a) := by
  have h' := Nat.ne_of_beq_eq_false h
  have hlt := binary64ExponentField_lt a
  have h4 : binary64ExponentField 0x4010000000000000 = 1025 := by decide
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_eq_decide, ble_eq_decide,
    decide_eq_true_eq] at hq
  rcases hq with ⟨he, hf⟩ | he
  · rw [spec_div_zero a _ he hf (by decide) (by decide)]
    simp [quarterWord, he, show signField 0x4010000000000000 = false by decide]
  · rw [spec_div_pow_two a _ (by omega) h' (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega)]
    simp only [quarterWord, beq_eq_false_of_ne (show binary64ExponentField a ≠ 0 by omega),
      Bool.cond_false, Nat.sub_eq, h4,
      show binary64ExponentField a + 1023 - 1025 = binary64ExponentField a - 2 by
        omega]

/-- A successful general cell check gives the source-order binary64 result. -/
private theorem generalCellCheck_sound {a b c n : ℕ} (h : generalCellCheck a b c n = true) :
    Model.Spec.add
      (Model.Spec.add
        (Model.Spec.div (Model.ofNatBits (fmt := FloatFormat.binary64) a)
          (Model.ofNatBits 0x4010000000000000))
        (Model.Spec.mul (Model.ofNatBits 0x3fe0000000000000) (Model.ofNatBits b)))
      (Model.Spec.mul (Model.ofNatBits 0x3fd0000000000000) (Model.ofNatBits c)) =
        Model.ofNatBits n := by
  unfold generalCellCheck at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hq⟩, hb⟩, hc⟩, hqa⟩, hhb⟩, hqc⟩, hs⟩, hn⟩ := h
  simp only [halfWord, quarterProductWord] at hhb hqc hs hn
  rw [spec_div_four a ha hq, spec_mul _ _ (by decide) (Nat.ne_of_beq_eq_false hb),
    spec_mul _ _ (by decide) (Nat.ne_of_beq_eq_false hc),
    spec_add _ _ (Nat.ne_of_beq_eq_false hqa) (Nat.ne_of_beq_eq_false hhb),
    spec_add _ _ (Nat.ne_of_beq_eq_false hs) (Nat.ne_of_beq_eq_false hqc)]
  rw [beq_eq_decide, decide_eq_true_eq] at hn
  exact congrArg _ hn

/-- The violations of the two roundings of a cell from the fields of `a / 4.0`, `0.5 * b` and
`0.25 * c`, of one sign with sign bit `s`, and of the word `n` of the result: zero exactly when the
exponent fields of each sum differ by at most 110, both sums are finite, and `n` is the word of the
final sum. -/
def sumsDefect (s ea ma eb mb ec mc n : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.sub (sumGap ea eb) 110)
    (Nat.sub (sumExponentInline ea ma eb mb) 2046))
    (Nat.sub (sumGap (sumExponentInline ea ma eb mb) ec) 110))
    (Nat.sub (sumExponentInline (sumExponentInline ea ma eb mb) (sumSignificandInline ea ma eb mb)
      ec mc) 2046))
    (Nat.sub n (Nat.lor (Nat.lor s (Nat.shiftLeft (sumExponentInline (sumExponentInline ea ma eb mb)
      (sumSignificandInline ea ma eb mb) ec mc) 52)) (Nat.sub (sumSignificandInline
      (sumExponentInline ea ma eb mb) (sumSignificandInline ea ma eb mb) ec mc)
      4503599627370496))))
    (Nat.sub (Nat.lor (Nat.lor s (Nat.shiftLeft (sumExponentInline (sumExponentInline ea ma eb mb)
      (sumSignificandInline ea ma eb mb) ec mc) 52)) (Nat.sub (sumSignificandInline
      (sumExponentInline ea ma eb mb) (sumSignificandInline ea ma eb mb) ec mc)
      4503599627370496)) n)

/-- The violations of the cell check for three normal words of one sign whose scaled values are
normal: the scalings by `1/4`, `1/2` and `1/4` are exact and the two sums are branch-free. The
fields are read with shifts and masks. -/
def cellDefect (a b c n : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.sub 3 (Nat.land (Nat.shiftRight a 52) 2047))
    (Nat.sub (Nat.land (Nat.shiftRight a 52) 2047) 2046))
    (Nat.sub 2 (Nat.land (Nat.shiftRight b 52) 2047)))
    (Nat.sub (Nat.land (Nat.shiftRight b 52) 2047) 2046))
    (Nat.sub 3 (Nat.land (Nat.shiftRight c 52) 2047)))
    (Nat.sub (Nat.land (Nat.shiftRight c 52) 2047) 2046))
    (Nat.land (Nat.xor a b) 9223372036854775808))
    (Nat.land (Nat.xor c b) 9223372036854775808))
    (sumsDefect (Nat.land a 9223372036854775808) (Nat.sub (Nat.land (Nat.shiftRight a 52) 2047) 2)
      (Nat.add 4503599627370496 (Nat.land a 4503599627370495))
      (Nat.sub (Nat.land (Nat.shiftRight b 52) 2047) 1)
      (Nat.add 4503599627370496 (Nat.land b 4503599627370495))
      (Nat.sub (Nat.land (Nat.shiftRight c 52) 2047) 2)
      (Nat.add 4503599627370496 (Nat.land c 4503599627370495)) n)

/-- The cell check for normal words of one sign: `cellDefect` vanishes. -/
def fastCellCheck (a b c n : ℕ) : Bool := Nat.beq (cellDefect a b c n) 0

/-- If `fastCellCheck a b c n` passes, then `n` is the binary64 word of
`(a / 4.0 + 0.5 * b) + 0.25 * c`. Every operation is the rounded one of FloatLib's specification.
The proof unfolds the check into bounds on the exponent fields and equal sign bits, under which the
three scalings are exact, and evaluates the two sums with SymLean's `spec_add` and `add_pack_fast`.
-/
private theorem fastCellCheck_sound {a b c n : ℕ} (h : fastCellCheck a b c n = true) :
    Model.Spec.add
      (Model.Spec.add
        (Model.Spec.div (Model.ofNatBits (fmt := FloatFormat.binary64) a)
          (Model.ofNatBits 0x4010000000000000))
        (Model.Spec.mul (Model.ofNatBits 0x3fe0000000000000) (Model.ofNatBits b)))
      (Model.Spec.mul (Model.ofNatBits 0x3fd0000000000000) (Model.ofNatBits c)) =
        Model.ofNatBits n := by
  unfold fastCellCheck cellDefect sumsDefect at h
  simp only [show ∀ x,
    Nat.land (Nat.shiftRight x 52) 2047 = binary64ExponentField x from fun _ ↦ rfl,
    show ∀ x, Nat.land x 4503599627370495 = fractionField x from fun _ ↦ rfl,
    sumExponentInline_eq, sumSignificandInline_eq] at h
  simp only [beq_eq_decide, decide_eq_true_eq, Nat.add_eq, Nat.sub_eq, Nat.add_eq_zero_iff,
    Nat.sub_eq_zero_iff_le] at h
  generalize hE1 : sumExponent (binary64ExponentField a - 2) (4503599627370496 + fractionField a)
    (binary64ExponentField b - 1) (4503599627370496 + fractionField b) = E1 at h
  generalize hM1 : sumSignificand (binary64ExponentField a - 2) (4503599627370496 + fractionField a)
    (binary64ExponentField b - 1) (4503599627370496 + fractionField b) = M1 at h
  generalize hE2 : sumExponent E1 M1 (binary64ExponentField c - 2)
    (4503599627370496 + fractionField c) = E2 at h
  generalize hM2def : sumSignificand E1 M1 (binary64ExponentField c - 2)
    (4503599627370496 + fractionField c) = M2 at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, hc1⟩, hc2⟩, hsb⟩, hsc⟩, h⟩ := h
  obtain ⟨⟨⟨⟨⟨hg1, hr2⟩, hg2⟩, ht⟩, hn1⟩, hn2⟩ := h
  have hsb' := signField_eq_of_xor hsb
  have hsc' := signField_eq_of_xor hsc
  have hfa := fractionField_lt a
  have hfb := fractionField_lt b
  have hfc := fractionField_lt c
  have h4 : binary64ExponentField 0x4010000000000000 = 1025 := by decide
  have h2 : binary64ExponentField 0x3fe0000000000000 = 1022 := by decide
  have h1 : binary64ExponentField 0x3fd0000000000000 = 1021 := by decide
  rw [spec_div_pow_two a _ (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega),
    spec_mul_pow_two (y := 0x3fe0000000000000) (x := b) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by omega) (by omega),
    spec_mul_pow_two (y := 0x3fd0000000000000) (x := c) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by omega) (by omega)]
  rw [h4, h2, h1, hsb', hsc',
    show binary64ExponentField a + 1023 - 1025 = binary64ExponentField a - 2 by omega,
    show binary64ExponentField b + 1022 - 1023 = binary64ExponentField b - 1 by omega,
    show binary64ExponentField c + 1021 - 1023 = binary64ExponentField c - 2 by omega]
  have h52 : (4503599627370496 : ℕ) = 2 ^ 52 := by norm_num
  rw [h52] at hE1 hM1 hE2 hM2def hn1 hn2
  have hr3 := sumSignificand_bounds (e1 := binary64ExponentField a - 2)
    (e2 := binary64ExponentField b - 1) (m1 := 2 ^ 52 + fractionField a)
    (m2 := 2 ^ 52 + fractionField b) (by omega) (by omega) (by omega) (by omega)
  rw [hM1] at hr3
  have hr1 := le_sumExponent (binary64ExponentField a - 2) (2 ^ 52 + fractionField a)
    (binary64ExponentField b - 1) (2 ^ 52 + fractionField b)
  rw [hE1] at hr1
  rw [spec_add _ _ (by rw [binary64ExponentField_pack]; omega)
      (by rw [binary64ExponentField_pack]; omega),
    add_pack_fast (by omega) (by omega) (by omega) (by omega) hfa hfb (by omega) (by omega),
    hE1, hM1]
  have hr : 2 ^ 52 + (M1 - 2 ^ 52) = M1 := by omega
  rw [spec_add _ _ (by rw [binary64ExponentField_pack]; omega)
      (by rw [binary64ExponentField_pack]; omega),
    add_pack_fast (by omega) (by omega) (by omega) (by omega) (by omega) hfc (by omega)
      (by rw [hr, hE2]; omega), hr, hE2, hM2def]
  have hM2 := sumSignificand_bounds (e1 := E1) (e2 := binary64ExponentField c - 2) (m1 := M1)
    (m2 := 2 ^ 52 + fractionField c) (by omega) (by omega) (by omega) (by omega)
  rw [hM2def] at hM2
  have hn := le_antisymm hn2 hn1
  rw [lor_eq_pack (by omega) (by omega), hsb'] at hn
  rw [hn]

/-- `n` is the word of `(a / 4.0 + 0.5 * b) + 0.25 * c`, every operation rounded to binary64. -/
def cellCheck (a b c n : ℕ) : Bool := fastCellCheck a b c n || generalCellCheck a b c n

/-- A successful cell check gives the source-order binary64 result with FloatLib's operations. -/
private theorem cellCheck_sound {a b c n : ℕ} (h : cellCheck a b c n = true) :
    Model.Spec.add
      (Model.Spec.add
        (Model.Spec.div (Model.ofNatBits (fmt := FloatFormat.binary64) a)
          (Model.ofNatBits 0x4010000000000000))
        (Model.Spec.mul (Model.ofNatBits 0x3fe0000000000000) (Model.ofNatBits b)))
      (Model.Spec.mul (Model.ofNatBits 0x3fd0000000000000) (Model.ofNatBits c)) =
        Model.ofNatBits n := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact fastCellCheck_sound h
  · exact generalCellCheck_sound h

/-! ### Windows -/

/-- What a node check proves about node `i` of a next-stage window with word `n`, against the
previous window with first node `ps`, `pl` words and word literal `p`: an interior node is covered
with its neighbours and is the rounded cell of their words, an endpoint node is covered and
copied. -/
def NodeSpec (ps pl p i n : ℕ) : Prop :=
  if 0 < i ∧ i < 8000 then
    ps + 1 ≤ i ∧ i + 2 ≤ ps + pl ∧
      Model.Spec.add
        (Model.Spec.add
          (Model.Spec.div (Model.ofNatBits (fmt := FloatFormat.binary64)
            (slot 64 (i - ps - 1) p)) (Model.ofNatBits 0x4010000000000000))
          (Model.Spec.mul (Model.ofNatBits 0x3fe0000000000000)
            (Model.ofNatBits (slot 64 (i - ps) p))))
        (Model.Spec.mul (Model.ofNatBits 0x3fd0000000000000)
          (Model.ofNatBits (slot 64 (i - ps + 1) p))) = Model.ofNatBits n
  else ps ≤ i ∧ i < ps + pl ∧ slot 64 (i - ps) p = n

/-- The general check of one node: an interior node is the rounded cell of its three neighbours,
an endpoint node is copied. -/
def edgeNodeCheck (ps pl p i n : ℕ) : Bool :=
  bif Nat.blt 0 i && Nat.blt i 8000 then
    Nat.ble (Nat.add ps 1) i && Nat.ble (Nat.add i 2) (Nat.add ps pl) &&
      cellCheck (slot 64 (Nat.sub (Nat.sub i ps) 1) p) (slot 64 (Nat.sub i ps) p)
        (slot 64 (Nat.add (Nat.sub i ps) 1) p) n
  else Nat.ble ps i && Nat.blt i (Nat.add ps pl) && Nat.beq (slot 64 (Nat.sub i ps) p) n

private theorem edgeNodeCheck_sound {ps pl p i n : ℕ} (h : edgeNodeCheck ps pl p i n = true) :
    NodeSpec ps pl p i n := by
  unfold edgeNodeCheck at h
  unfold NodeSpec
  by_cases hint : 0 < i ∧ i < 8000
  · rw [ite_eq_left hint]
    simp only [blt_eq_decide, ble_eq_decide, hint.1, hint.2, decide_true, Bool.and_true,
      Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq, Nat.add_eq, Nat.sub_eq] at h
    exact ⟨h.1.1, h.1.2, cellCheck_sound h.2⟩
  · rw [ite_eq_right hint]
    simp only [blt_eq_decide, ble_eq_decide, beq_eq_decide, Nat.add_eq, Nat.sub_eq] at h
    have hb : (decide (0 < i) && decide (i < 8000)) = false := by
      simpa [Bool.and_eq_false_iff] using hint
    simp only [hb, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

/-- `cellDefect` vanishes on `count` consecutive cells: the words of cell `m` are the slots `m`,
`m + 1` and `m + 2` of `q` and the slot `m` of `r`. Each step shifts both literals by one word, so
the expression reading a word is shared by the three cells that use it. -/
def cellsCheck (count : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool) (fun _ _ ↦ true)
    (fun _ ih q r ↦ Nat.beq (cellDefect (Nat.land q 18446744073709551615)
        (Nat.land (Nat.shiftRight q 64) 18446744073709551615)
        (Nat.land (Nat.shiftRight (Nat.shiftRight q 64) 64) 18446744073709551615)
        (Nat.land r 18446744073709551615)) 0 &&
      ih (Nat.shiftRight q 64) (Nat.shiftRight r 64)) count

private theorem slot_succ_shift (k x : ℕ) :
    slot 64 k (Nat.shiftRight x 64) = slot 64 (k + 1) x := by
  rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, show (64 : ℕ) = 64 * 1 by norm_num,
    slot_div_two_pow]

private theorem cellsCheck_sound {count : ℕ} :
    ∀ {q r : ℕ}, cellsCheck count q r = true → ∀ m < count,
    cellDefect (slot 64 m q) (slot 64 (m + 1) q) (slot 64 (m + 2) q) (slot 64 m r) = 0 := by
  induction count with
  | zero => intro q r _ m hm; omega
  | succ k ih =>
    intro q r h m hm
    change (Nat.beq _ 0 && cellsCheck k (Nat.shiftRight q 64) (Nat.shiftRight r 64)) = true at h
    rw [Bool.and_eq_true, beq_eq_decide, decide_eq_true_eq] at h
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      rw [show (0 + 2 : ℕ) = 0 + 1 + 1 from rfl, ← slot_succ_shift, ← slot_succ_shift]
      exact h.1
    · have := ih h.2 (m - 1) (by omega)
      rw [slot_succ_shift, slot_succ_shift, slot_succ_shift, slot_succ_shift,
        show m - 1 + 1 = m by omega, show m - 1 + 1 + 1 = m + 1 by omega,
        show m + 1 + 1 = m + 2 by omega] at this
      exact this

/-- First node of the interior part `[2, 7998]` of window `t + 1`. -/
def interiorStart (t : ℕ) : ℕ :=
  Nat.add (windowStart (Nat.add t 1)) (Nat.sub 2 (windowStart (Nat.add t 1)))

/-- One past the last node of the interior part of window `t + 1`. -/
def interiorEnd (t : ℕ) : ℕ :=
  Nat.sub (Nat.add (windowStart (Nat.add t 1)) (windowLength (Nat.add t 1)))
    (Nat.sub (Nat.add (windowStart (Nat.add t 1)) (windowLength (Nat.add t 1))) 7999)

/-- Every node of window `t + 1` passes its check against window `t`: the nodes before and after
the interior part with `edgeNodeCheck`, the interior part with one coverage check and
`cellsCheck` on the two shifted window literals. -/
def transitionCheck (t : ℕ) : Bool :=
  natAll (Nat.sub (interiorStart t) (windowStart (Nat.add t 1))) (fun j ↦
      edgeNodeCheck (windowStart t) (windowLength t) (windowBlocks t)
        (Nat.add (windowStart (Nat.add t 1)) j) (windowWord (Nat.add t 1) j)) &&
    natAll (Nat.sub (windowLength (Nat.add t 1))
      (Nat.sub (interiorEnd t) (windowStart (Nat.add t 1)))) (fun j ↦
      edgeNodeCheck (windowStart t) (windowLength t) (windowBlocks t)
        (Nat.add (interiorEnd t) j)
        (windowWord (Nat.add t 1)
          (Nat.add (Nat.sub (interiorEnd t) (windowStart (Nat.add t 1))) j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.sub (Nat.add (windowStart t) 1) (interiorStart t))
      (Nat.sub (Nat.add (interiorEnd t) 1) (Nat.add (windowStart t) (windowLength t))))
      (Nat.sub (interiorStart t) (interiorEnd t))) 0 &&
    cellsCheck (Nat.sub (interiorEnd t) (interiorStart t))
      (Nat.shiftRight (windowBlocks t)
        (Nat.mul 64 (Nat.sub (Nat.sub (interiorStart t) 1) (windowStart t))))
      (Nat.shiftRight (windowBlocks (Nat.add t 1))
        (Nat.mul 64 (Nat.sub (interiorStart t) (windowStart (Nat.add t 1)))))

private theorem slot_shift (k m x : ℕ) :
    slot 64 k (Nat.shiftRight x (64 * m)) = slot 64 (k + m) x := by
  rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, slot_div_two_pow]

/-- A successful transition check gives the node specification of every node of window `t + 1`. -/
theorem transitionCheck_sound {t j : ℕ} (h : transitionCheck t = true)
    (hj : j < windowLength (t + 1)) :
    NodeSpec (windowStart t) (windowLength t) (windowBlocks t) (windowStart (t + 1) + j)
      (windowWord (t + 1) j) := by
  unfold transitionCheck at h
  simp only [Bool.and_eq_true, beq_eq_decide, decide_eq_true_eq, Nat.add_eq, Nat.sub_eq,
    Nat.mul_eq, Nat.add_eq_zero_iff, Nat.sub_eq_zero_iff_le] at h
  obtain ⟨⟨⟨hlo, hhi⟩, ⟨⟨hc1, hc2⟩, hc3⟩⟩, hcells⟩ := h
  have hs : interiorStart t = windowStart (t + 1) + (2 - windowStart (t + 1)) := rfl
  have he : interiorEnd t = windowStart (t + 1) + windowLength (t + 1) -
      (windowStart (t + 1) + windowLength (t + 1) - 7999) := rfl
  by_cases h1 : windowStart (t + 1) + j < interiorStart t
  · exact edgeNodeCheck_sound (natAll_spec hlo (by omega))
  · by_cases h2 : interiorEnd t ≤ windowStart (t + 1) + j
    · have := natAll_spec hhi (j := j - (interiorEnd t - windowStart (t + 1))) (by omega)
      rw [show interiorEnd t + (j - (interiorEnd t - windowStart (t + 1))) =
          windowStart (t + 1) + j by omega,
        show interiorEnd t - windowStart (t + 1) + (j - (interiorEnd t - windowStart (t + 1))) =
          j by omega] at this
      exact edgeNodeCheck_sound this
    · have hd := cellsCheck_sound hcells (windowStart (t + 1) + j - interiorStart t) (by omega)
      rw [slot_shift, slot_shift, slot_shift, slot_shift] at hd
      unfold NodeSpec
      rw [ite_eq_left (by omega)]
      refine ⟨by omega, by omega, ?_⟩
      have e1 : windowStart (t + 1) + j - windowStart t - 1 =
          windowStart (t + 1) + j - interiorStart t + (interiorStart t - 1 - windowStart t) := by
        omega
      have e2 : windowStart (t + 1) + j - windowStart t =
          windowStart (t + 1) + j - interiorStart t + 1 +
            (interiorStart t - 1 - windowStart t) := by omega
      have e3 : windowStart (t + 1) + j - windowStart t + 1 =
          windowStart (t + 1) + j - interiorStart t + 2 +
            (interiorStart t - 1 - windowStart t) := by omega
      have e4 : j = windowStart (t + 1) + j - interiorStart t +
          (interiorStart t - windowStart (t + 1)) := by omega
      rw [← e3, ← e2, ← e1, ← e4] at hd
      exact fastCellCheck_sound (by
        rw [fastCellCheck, show windowWord (t + 1) j = slot 64 j (windowBlocks (t + 1)) from rfl,
          hd]
        rfl)

/-- Every word of window `t` is the original word at its node, and the final node is zero. -/
def initialCheck (t : ℕ) : Bool :=
  natAll (windowLength t) fun j ↦
    bif Nat.beq (Nat.add (windowStart t) j) 8000 then Nat.beq (windowWord t j) 0
    else Nat.blt (Nat.add (windowStart t) j) 8000 &&
      Nat.beq (rawWord (Nat.add (windowStart t) j)) (windowWord t j)

end DeGregorio.Profiles.ReplayTables
