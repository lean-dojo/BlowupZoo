/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.StageBounds
public import NavierStokes.Nonuniqueness.EvenResidual.FamilyValues
public import NavierStokes.Nonuniqueness.Determinant.ResidualMagnitudeSums
public import CAS.Numerics.PackedSignedRows

/-!
# Weighted absolute sums of the stored rows of the even kernel

The row error budget of the even kernel needs, for every data source, field and column, the sums
`∑_m |d_m| w(m)` of the data entries `evSrcInt` against the weights `1`, `2m + 1` and `(2m + 1)^2`
(`resStageWt`), and, for every family row of the kernel, the sum of its absolute rounded integers.
Both are computed on packed rows: `absRow` replaces every biased slot of a row by the absolute
value of its entry with a few operations on the whole row (`absRow_packSlots`: the top bits mark
the nonnegative entries, as in `zPosSum`, and the negated row is `2^W` minus the row slotwise).
The data sums of a field are then one packed sum over the radial index, the three weights in three
blocks of `128 · 150` bits (`evStageCols`), and the family sums are a remainder modulo
`2^160 - 1` of the packed absolute row (`evFamAbsSum`). The checks `evStageCheck` and
`evFamCheck` compare stored literals with them, block by block or slot by slot, and give the real
sums (`sum_abs_evSrcInt_of_check`, `sum_abs_evFamRowInt_of_check`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant

/-! ### Packed absolute rows -/

/-- The positive parts of the biased slots of width `W` of a row of `n` slots: the top bit of
every slot marks the slots at least `2^(W-1)`, whose low bits are kept. -/
def posRow (W n b : ℕ) : ℕ :=
  Nat.land b (Nat.mul (Nat.shiftRight (Nat.land b (constSlots W n (Nat.pow 2 (Nat.sub W 1))))
    (Nat.sub W 1)) (Nat.sub (Nat.pow 2 (Nat.sub W 1)) 1))

/-- The biased row of the negated entries: `2^W` minus every slot. -/
def negRow (W n b : ℕ) : ℕ := Nat.sub (Nat.mul 2 (constSlots W n (Nat.pow 2 (Nat.sub W 1)))) b

/-- The row of the absolute values of the entries of a biased row. -/
def absRow (W n b : ℕ) : ℕ := Nat.add (posRow W n b) (posRow W n (negRow W n b))

/-- For positive slot width, the packed positive-part operation keeps exactly the low bits of slots
at least the signed bias and replaces the other slots by zero. -/
theorem posRow_packSlots {W n : ℕ} (hW : 1 ≤ W) {B : ℕ → ℕ} (hB : ∀ q < n, B q < 2 ^ W) :
    posRow W n (packSlots W n B) =
      packSlots W n fun q ↦ if 2 ^ (W - 1) ≤ B q then B q - 2 ^ (W - 1) else 0 := by
  have hW0 : 0 < W := hW
  have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hH : Nat.land (packSlots W n B) (constSlots W n (Nat.pow 2 (Nat.sub W 1))) =
      packSlots W n fun q ↦ B q / 2 ^ (W - 1) * 2 ^ (W - 1) := by
    rw [constSlots_eq hW0, land_packSlots hB (fun _ _ ↦ by
      change 2 ^ (W - 1) < 2 ^ W; exact Nat.pow_lt_pow_right (by norm_num) (by omega))]
    exact packSlots_congr fun q hq ↦ land_two_pow_pred (hB q hq)
  have hS : Nat.shiftRight (packSlots W n fun q ↦ B q / 2 ^ (W - 1) * 2 ^ (W - 1))
      (Nat.sub W 1) = packSlots W n fun q ↦ B q / 2 ^ (W - 1) := by
    rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
    have : (packSlots W n fun q ↦ B q / 2 ^ (W - 1) * 2 ^ (W - 1)) =
        2 ^ (W - 1) * packSlots W n fun q ↦ B q / 2 ^ (W - 1) := by
      rw [mul_packSlots]; exact packSlots_congr fun q _ ↦ Nat.mul_comm _ _
    rw [this, Nat.sub_eq, Nat.mul_div_cancel_left _ (by positivity)]
  have hM : Nat.mul (packSlots W n fun q ↦ B q / 2 ^ (W - 1))
      (Nat.sub (Nat.pow 2 (Nat.sub W 1)) 1) =
      packSlots W n fun q ↦ (2 ^ (W - 1) - 1) * (B q / 2 ^ (W - 1)) := by
    rw [Nat.mul_eq, Nat.mul_comm, ← mul_packSlots]; rfl
  have hle1 : ∀ q < n, B q / 2 ^ (W - 1) ≤ 1 := fun q hq ↦ by
    have := hB q hq
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega))
  unfold posRow
  rw [hH, hS, hM, land_packSlots hB (fun q hq ↦ by
      have := hle1 q hq
      have h2 : (2 ^ (W - 1) - 1) * (B q / 2 ^ (W - 1)) ≤ 2 ^ (W - 1) - 1 :=
        (Nat.mul_le_mul_left _ this).trans (by rw [Nat.mul_one])
      have h3 : 2 ^ (W - 1) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega)]
  refine packSlots_congr fun q hq ↦ ?_
  rcases Nat.lt_or_ge (B q) (2 ^ (W - 1)) with hlt | hge
  · rw [Nat.div_eq_of_lt hlt, Nat.mul_zero, ite_eq_right (not_le.mpr hlt)]
    change B q &&& 0 = 0
    exact Nat.and_zero _
  · have h1 : B q / 2 ^ (W - 1) = 1 := le_antisymm (hle1 q hq)
      ((Nat.le_div_iff_mul_le (by positivity)).mpr (by omega))
    rw [h1, Nat.mul_one, ite_eq_left hge]
    change B q &&& 2 ^ (W - 1) - 1 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_sub_mod hge,
      Nat.mod_eq_of_lt (by have := hB q hq; omega)]

/-- The packed negation operation replaces every slot `B q ≤ 2^W` by `2^W-B q`; the positional-sum
identity holds even at the endpoints of that interval. -/
theorem negRow_packSlots {W n : ℕ} (hW : 1 ≤ W) {B : ℕ → ℕ} (hB : ∀ q < n, B q ≤ 2 ^ W) :
    negRow W n (packSlots W n B) = packSlots W n fun q ↦ 2 ^ W - B q := by
  have h2 : Nat.mul 2 (constSlots W n (Nat.pow 2 (Nat.sub W 1))) =
      packSlots W n fun _ ↦ 2 ^ W := by
    rw [constSlots_eq (by omega), Nat.mul_eq, mul_packSlots]
    refine packSlots_congr fun q _ ↦ ?_
    change 2 * 2 ^ (W - 1) = 2 ^ W
    rw [← pow_succ']
    congr 1
    omega
  have hsum : packSlots W n B + packSlots W n (fun q ↦ 2 ^ W - B q) =
      packSlots W n fun _ ↦ 2 ^ W := by
    rw [packSlots_add]
    exact packSlots_congr fun q hq ↦ by have := hB q hq; omega
  unfold negRow
  rw [h2, Nat.sub_eq]
  omega

/-- **The packed absolute row.** For entries of absolute value at most `2^g`, `g + 1 < W`,
`absRow` of the biased row is the row of the absolute values. -/
theorem absRow_packSlots {W n g : ℕ} (hg : g + 1 < W) {c : ℕ → ℤ}
    (hc : ∀ q < n, |c q| ≤ 2 ^ g) :
    absRow W n (packSlots W n fun q ↦ (c q + 2 ^ (W - 1)).toNat) =
      packSlots W n fun q ↦ (c q).natAbs := by
  have hW : 1 ≤ W := by omega
  set P : ℕ := 2 ^ (W - 1) with hP
  have hgP : 2 ^ g < P := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2W : 2 ^ W = 2 * P := by rw [hP, ← pow_succ']; congr 1; omega
  have hgP' : (2 : ℤ) ^ g < P := by exact_mod_cast hgP
  set B : ℕ → ℕ := fun q ↦ (c q + P).toNat with hBdef
  have hBc : ∀ q < n, (B q : ℤ) = c q + P := fun q hq ↦ by
    have := abs_le.mp (hc q hq)
    exact Int.toNat_of_nonneg (by linarith)
  have hBlt : ∀ q < n, B q < 2 ^ W := fun q hq ↦ by
    have := abs_le.mp (hc q hq)
    have h := hBc q hq
    have : (B q : ℤ) < 2 * P := by linarith
    rw [h2W]; exact_mod_cast this
  have hBpos : ∀ q < n, 0 < B q := fun q hq ↦ by
    have := abs_le.mp (hc q hq)
    have h := hBc q hq
    have : (0 : ℤ) < B q := by linarith
    exact_mod_cast this
  have hpos := posRow_packSlots hW hBlt
  have hneg := negRow_packSlots hW (B := B) fun q hq ↦ (hBlt q hq).le
  have hpos2 := posRow_packSlots hW (B := fun q ↦ 2 ^ W - B q)
    fun q hq ↦ by have := hBpos q hq; have := Nat.one_le_two_pow (n := W); omega
  have e : (packSlots W n fun q ↦ (c q + 2 ^ (W - 1)).toNat) = packSlots W n B := rfl
  rw [e, absRow, Nat.add_eq, hpos, hneg, hpos2, packSlots_add]
  refine packSlots_congr fun q hq ↦ ?_
  have h := hBc q hq
  have hca := abs_le.mp (hc q hq)
  rw [← hP, h2W]
  rcases le_or_gt 0 (c q) with hc0 | hc0
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hc0
    rw [hk] at h hca
    have hB' : B q = k + P := by exact_mod_cast h
    have hkP : k < P := by exact_mod_cast hca.2.trans_lt hgP'
    rw [hk, Int.natAbs_natCast, hB']
    split_ifs <;> omega
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hc0.le
    rw [hk] at h hca
    have hkP : (k : ℤ) < P := by linarith
    have hkP' : k < P := by exact_mod_cast hkP
    have hk0 : 0 < k := by
      have : (0 : ℤ) < k := by linarith
      exact_mod_cast this
    have hB' : B q + k = P := by
      have : (B q : ℤ) + k = P := by linarith
      exact_mod_cast this
    rw [hk, Int.natAbs_neg, Int.natAbs_natCast]
    split_ifs <;> omega

/-! ### The data sources -/

/-- The weights `1`, `2m + 1`, `(2m + 1)^2` of the three blocks of `128 · 150` bits. -/
def wtPack (m : ℕ) : ℕ :=
  Nat.add 1 (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 2 m) 1) 19200)
    (Nat.shiftLeft (Nat.mul (Nat.add (Nat.mul 2 m) 1) (Nat.add (Nat.mul 2 m) 1)) 38400))

/-- The weighted absolute columns of the field `a` and the source `src`: block `j` of `128 · 150`
bits holds the slots `∑_m |slot 150 a + l of evDataRow src m| · resStageWt j m`. -/
def evStageCols (src a : ℕ) : ℕ :=
  natSum (evNrows evenKernel src) fun m ↦
    Nat.mul (absRow 128 150 (slot (128 * 150) a (evDataRow evenKernel src m))) (wtPack m)

/-- The weighted absolute columns of the source `src`, the field `a` in the block `a` of
`3 · 128 · 150` bits. -/
def evStagePack (src : ℕ) : ℕ := packSlots 57600 19 (evStageCols src)

/-- The check of a stored literal of the source `src` at the field `a`. -/
def evStageCheck (lit src a : ℕ) : Bool := Nat.beq (slot 57600 a lit) (evStageCols src a)

/-- The field block of a data row as a packed biased row. -/
theorem slot_block_evDataRow {src : ℕ} (hs : src < 7) {a : ℕ} (ha : a < 19) {m : ℕ}
    (hm : m < evNrows evenKernel src) :
    slot (128 * 150) a (evDataRow evenKernel src m) =
      packSlots 128 150 fun l ↦ (evSrcInt src a l m + 2 ^ (128 - 1)).toNat := by
  rw [← packSlots_slot (slot_lt (128 * 150) a (evDataRow evenKernel src m))]
  refine packSlots_congr fun l hl ↦ ?_
  rw [slot_slot_mul hl, ← signedSlot_evDataRow hs ha hl hm, signedSlot,
    show slotBias 128 = 2 ^ (128 - 1) from slotBias_succ 127]
  simp

/-- The weighted absolute column of the block `j`. -/
def evStageColNat (src a j l : ℕ) : ℕ :=
  ∑ m ∈ range (evNrows evenKernel src), (evSrcInt src a l m).natAbs * (2 * m + 1) ^ j

/-- For valid sources, stored fields, angular columns and the three weights, each weighted
absolute-column sum fits in 128 bits, so packing the columns introduces no carries. -/
theorem evStageColNat_lt {src : ℕ} (hs : src < 7) {a : ℕ} (ha : a < 19) {l : ℕ} (hl : l < 150)
    {j : ℕ} (hj : j < 3) : evStageColNat src a j l < 2 ^ 128 := by
  have hn := evNrows_le_301 src
  have hterm : ∀ m ∈ range (evNrows evenKernel src),
      (evSrcInt src a l m).natAbs * (2 * m + 1) ^ j ≤ 2 ^ 44 * 603 ^ 2 := by
    intro m hm
    have hm' := mem_range.mp hm
    have h1 : (evSrcInt src a l m).natAbs ≤ 2 ^ 44 := by
      have := abs_evSrcInt_le hs ha hl hm'
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    have h2 : (2 * m + 1) ^ j ≤ 603 ^ 2 :=
      (Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact Nat.mul_le_mul h1 h2
  calc evStageColNat src a j l ≤ ∑ _m ∈ range (evNrows evenKernel src), 2 ^ 44 * 603 ^ 2 :=
        sum_le_sum hterm
    _ ≤ 301 * (2 ^ 44 * 603 ^ 2) := by rw [sum_const, card_range, smul_eq_mul]; gcongr
    _ < 2 ^ 128 := by norm_num

/-- The weight multiplier places `1`, `2*m+1` and `(2*m+1)^2` in three consecutive blocks of 150
slots of width 128. -/
theorem wtPack_eq (m : ℕ) : wtPack m = 1 + ((2 * m + 1) +
    (2 * m + 1) ^ 2 * 2 ^ (128 * 150)) * 2 ^ (128 * 150) := by
  have e1 : (128 * 150 : ℕ) = 19200 := by norm_num
  have e2 : (2 : ℕ) ^ 38400 = 2 ^ 19200 * 2 ^ 19200 := by rw [← pow_add]
  have hshl (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
  unfold wtPack
  rw [e1, Nat.mul_eq, Nat.add_eq, Nat.add_eq, Nat.add_eq, Nat.mul_eq, hshl, hshl, e2]
  generalize (2 : ℕ) ^ 19200 = K
  ring

/-- For each stored field and source, the packed weighted sum is exactly the three blocks of 150
absolute-column sums, in increasing weight order. -/
theorem evStageCols_eq {src : ℕ} (hs : src < 7) {a : ℕ} (ha : a < 19) :
    evStageCols src a = packSlots 128 150 (evStageColNat src a 0) +
      (packSlots 128 150 (evStageColNat src a 1) +
        packSlots 128 150 (evStageColNat src a 2) * 2 ^ (128 * 150)) * 2 ^ (128 * 150) := by
  unfold evStageCols
  rw [natSum_eq_sum]
  generalize hK : (2 : ℕ) ^ (128 * 150) = K
  have hrow : ∀ m ∈ range (evNrows evenKernel src),
      Nat.mul (absRow 128 150 (slot (128 * 150) a (evDataRow evenKernel src m))) (wtPack m) =
      packSlots 128 150 (fun l ↦ (evSrcInt src a l m).natAbs * (2 * m + 1) ^ 0) +
        (packSlots 128 150 (fun l ↦ (evSrcInt src a l m).natAbs * (2 * m + 1) ^ 1) +
          packSlots 128 150 (fun l ↦ (evSrcInt src a l m).natAbs * (2 * m + 1) ^ 2) * K) * K := by
    intro m hm
    rw [slot_block_evDataRow hs ha (mem_range.mp hm),
      absRow_packSlots (g := 44) (by norm_num) fun l hl ↦ abs_evSrcInt_le hs ha hl
        (mem_range.mp hm), wtPack_eq, hK, Nat.mul_eq]
    have hP : ∀ j, packSlots 128 150 (fun l ↦ (evSrcInt src a l m).natAbs * (2 * m + 1) ^ j) =
        (2 * m + 1) ^ j * packSlots 128 150 (fun l ↦ (evSrcInt src a l m).natAbs) := fun j ↦ by
      rw [mul_packSlots]; exact packSlots_congr fun l _ ↦ Nat.mul_comm _ _
    rw [hP 0, hP 1, hP 2]
    ring
  rw [sum_congr rfl hrow]
  simp only [evStageColNat, packSlots_eq_sum, sum_add_distrib, ← sum_mul]
  rw [sum_comm (f := fun m l ↦ (evSrcInt src a l m).natAbs * (2 * m + 1) ^ 0 * 2 ^ (128 * l)),
    sum_comm (f := fun m l ↦ (evSrcInt src a l m).natAbs * (2 * m + 1) ^ 1 * 2 ^ (128 * l)),
    sum_comm (f := fun m l ↦ (evSrcInt src a l m).natAbs * (2 * m + 1) ^ 2 * 2 ^ (128 * l))]
  simp only [sum_mul]

/-- **The data sums.** A passing check of the source `src` at the field `a` gives the weighted
sums of the absolute data entries `evSrcInt src a l m`. -/
theorem sum_abs_evSrcInt_of_check {lit src a : ℕ} (h : evStageCheck lit src a = true)
    (ha : a < 19) (hs : src < 7) {l j : ℕ} (hl : l < 150) (hj : j < 3) :
    ∑ m ∈ range (evNrows evenKernel src), |(evSrcInt src a l m : ℝ)| * (resStageWt j m : ℝ) =
      (slot 128 (450 * a + (150 * j + l)) lit : ℝ) := by
  have h1 := Nat.eq_of_beq_eq_true h
  have hP (j' : ℕ) (hj' : j' < 3) : packSlots 128 150 (evStageColNat src a j') <
      2 ^ (128 * 150) := packSlots_lt fun l hl ↦ evStageColNat_lt hs ha hl hj'
  have hslot : slot 128 (450 * a + (150 * j + l)) lit = evStageColNat src a j l := by
    rw [← slot_slot_mul (by omega : 150 * j + l < 450),
      show (128 * 450 : ℕ) = 57600 by norm_num, h1, evStageCols_eq hs ha,
      slot_add_mul_pow (hP 0 (by norm_num))]
    interval_cases j
    · rw [ite_eq_left (by omega), show 150 * 0 + l = l by omega, slot_packed_eq
        (fun l hl ↦ evStageColNat_lt hs ha hl (by norm_num)), ite_eq_left hl]
    · rw [ite_eq_right (by omega), slot_add_mul_pow (hP 1 (by norm_num)),
        ite_eq_left (by omega), show 150 * 1 + l - 150 = l by omega,
        slot_packed_eq (fun l hl ↦ evStageColNat_lt hs ha hl (by norm_num)), ite_eq_left hl]
    · rw [ite_eq_right (by omega), slot_add_mul_pow (hP 1 (by norm_num)),
        ite_eq_right (by omega), show 150 * 2 + l - 150 - 150 = l by omega,
        slot_packed_eq (fun l hl ↦ evStageColNat_lt hs ha hl (by norm_num)), ite_eq_left hl]
  rw [hslot, evStageColNat]
  push_cast
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Nat.cast_natAbs, Int.cast_abs]
  interval_cases j <;> simp [resStageWt_zero, resStageWt_one, resStageWt_two]

/-! ### The family rows -/

/-- The stored rows of the kernel families pass the guard on `famLen + 1` slots. -/
theorem evenKernel_famGuard {f l : ℕ} (hf : f < 12) (hl : l < 150) :
    signedGuardCheck 160 71 (evenKernel.famLen f + 1) ((evenKernel.fam f).getD l 0) = true := by
  interval_cases f
  · exact (resFamList11_getD hl).2
  · exact (resFamList13_getD hl).2
  · exact (resFamList14_getD hl).2
  · exact (resFamList15_getD hl).2
  · exact (evFamList2_getD hl).2
  · exact (resFamList16_getD hl).2
  · exact (resFamList17_getD hl).2
  · exact (evFamList3_getD hl).2
  · exact (evFamList4_getD hl).2
  · exact (evFamList0_getD hl).2
  · exact (evFamList1_getD hl).2
  · exact (evFamList5_getD hl).2

/-- `∑_u |slot u + 1 of the row l of the kernel family f|`: the packed absolute row of the slots
`1, …, famLen` modulo `2^160 - 1`. -/
def evFamAbsSum (f l : ℕ) : ℕ :=
  Nat.mod (absRow 160 (evenKernel.famLen f) (Nat.shiftRight ((evenKernel.fam f).getD l 0) 160))
    (Nat.sub (Nat.pow 2 160) 1)

/-- The family sums in slots `150 f + l` of `128` bits. -/
def evFamAbsPack : ℕ := packSlots 128 1800 fun t ↦ evFamAbsSum (t / 150) (t % 150)

/-- The check of the stored sums of the kernel family `f`, slot by slot. -/
def evFamCheck (lit f : ℕ) : Bool :=
  natAll 150 fun l ↦ Nat.beq (slot 128 (150 * f + l) lit) (evFamAbsSum f l)

/-- For a valid family and angular row, reducing its packed absolute coefficients modulo `2^160-1`
gives their true sum; the family bound keeps that sum below the modulus. -/
theorem sum_abs_evFamRowInt_eq {f l : ℕ} (hf : f < 12) (hl : l < 150) :
    ∑ u ∈ range (evenKernel.famLen f), |(evFamRowInt f l (2 * u + evFamPar f) : ℝ)| =
      (evFamAbsSum f l : ℝ) := by
  have hn : evenKernel.famLen f ≤ 301 := by interval_cases f <;> decide
  set row := (evenKernel.fam f).getD l 0
  set n := evenKernel.famLen f
  have hg := evenKernel_famGuard hf hl
  have hlt : row < 2 ^ (160 * (n + 1)) := lt_of_signedGuardCheck hg
  have hc : ∀ u < n, |signedSlot 160 (u + 1) row| ≤ 2 ^ 70 := fun u hu ↦ by
    have h := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) hg (by omega : u + 1 < n + 1)
    rw [show slotBias 71 = 2 ^ 70 from slotBias_succ 70] at h
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h
  have hshift : Nat.shiftRight row 160 =
      packSlots 160 n fun u ↦ (signedSlot 160 (u + 1) row + 2 ^ (160 - 1)).toNat := by
    have hq : row / 2 ^ (160 * 1) < 2 ^ (160 * n) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact hlt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, show (160 : ℕ) = 160 * 1 by norm_num,
      ← packSlots_slot hq]
    refine packSlots_congr fun u _ ↦ ?_
    rw [slot_div_two_pow, signedSlot, show slotBias 160 = 2 ^ (160 - 1) from slotBias_succ 159]
    simp
  have habs := absRow_packSlots (W := 160) (g := 70) (by norm_num) hc
  have hsum : ∑ u ∈ range n, (signedSlot 160 (u + 1) row).natAbs < 2 ^ 160 - 1 := by
    calc ∑ u ∈ range n, (signedSlot 160 (u + 1) row).natAbs ≤ ∑ _u ∈ range n, 2 ^ 70 :=
          sum_le_sum fun u hu ↦ by
            have := hc u (mem_range.mp hu)
            rw [Int.abs_eq_natAbs] at this
            exact_mod_cast this
      _ ≤ 301 * 2 ^ 70 := by rw [sum_const, card_range, smul_eq_mul]; gcongr
      _ < 2 ^ 160 - 1 := by norm_num
  have hval : evFamAbsSum f l = ∑ u ∈ range n, (signedSlot 160 (u + 1) row).natAbs := by
    unfold evFamAbsSum
    rw [hshift, habs]
    change packSlots 160 n _ % (2 ^ 160 - 1) = _
    rw [packSlots_mod, Nat.mod_eq_of_lt hsum]
  rw [hval]
  push_cast
  refine sum_congr rfl fun u hu ↦ ?_
  rw [Nat.cast_natAbs, Int.cast_abs, evenKernel_famSlot hf hl (mem_range.mp hu)]

/-- **The family sums.** A passing check of the kernel family `f` gives the absolute sums of its
rounded rows. -/
theorem sum_abs_evFamRowInt_of_check {lit f : ℕ} (h : evFamCheck lit f = true) (hf : f < 12)
    {l : ℕ} (hl : l < 150) :
    ∑ u ∈ range (evenKernel.famLen f), |(evFamRowInt f l (2 * u + evFamPar f) : ℝ)| =
      (slot 128 (150 * f + l) lit : ℝ) := by
  rw [sum_abs_evFamRowInt_eq hf hl, Nat.eq_of_beq_eq_true (natAll_spec h hl)]

end NavierStokes.Nonuniqueness.EvenResidual
