/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyDataPack
public import CAS.Numerics.PackedSpreadSteps
public import Std.Tactic.BVDecide.Normalize.BitVec

/-!
# Packed rows of the energy data

The primitives of the packed data rows of the energy kernel, which do not depend on the fields: a
stored row of 150 slots of 40 bits spread to slots of 128 bits in eight steps and scaled by `2^s`
(`spreadRow`, `spreadRow_eq`, `spreadRow_cast`, `spreadRow_mod`), the rows `zeroRow40`, `cc128`,
`oo128`, `ones128` of constant slots and the packed zero data row `energyZeroData`, and the bound
check `dataGuard`: every slot of `x + 2^44` lies in `[2^127, 2^127 + 2^45)` (`guard_slot`). The
data rows of a family of fields built from them are `Shifted.dataFast`
(`NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData`).
-/

@[expose] public section

set_option exponentiation.threshold 20000

namespace NavierStokes.Nonuniqueness.Determinant

open FiniteRank CAS.Numerics Finset

/-! ### Stored rows spread to 128 bits -/

/-- The stored row of zeros. -/
def zeroRow40 : ℕ := packSlots 40 150 fun _ ↦ 2 ^ 39

/-- A stored row spread to 128 bits and scaled by `2^s`. -/
def spreadRow (s x : ℕ) : ℕ := Nat.mul (spread 40 128 8 x) (2 ^ s)

/-- Spreading a row of 150 slots of 40 bits. -/
theorem spreadRow_eq (s : ℕ) {x : ℕ} (hx : x < 2 ^ (40 * 150)) :
    spreadRow s x = packSlots 128 256 fun l ↦ slot 40 l x * 2 ^ s := by
  have hx' : x < 2 ^ (40 * 2 ^ 8) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
    (by norm_num))
  have hpack := packSlots_slot hx'
  unfold spreadRow
  conv_lhs => rw [← hpack]
  rw [spread_packSlots (by norm_num) (fun k ↦ slot_lt _ _ _),
    Nat.mul_eq, Nat.mul_comm, mul_packSlots]
  simp only [Nat.mul_comm (2 ^ s)]
  rfl

/-- The slots of a row of 150 slots of 40 bits past the row are zero. -/
theorem slot40_eq_zero {x : ℕ} (hx : x < 2 ^ (40 * 150)) {l : ℕ} (hl : 150 ≤ l) :
    slot 40 l x = 0 := by
  rw [slot_eq, Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
    (by omega))), Nat.zero_mod]

/-- The integer value of a spread row: the first 150 slots. -/
theorem spreadRow_cast (s : ℕ) {x : ℕ} (hx : x < 2 ^ (40 * 150)) :
    (spreadRow s x : ℤ) = ∑ l ∈ range 150, ((slot 40 l x * 2 ^ s : ℕ) : ℤ) * 2 ^ (128 * l) := by
  rw [spreadRow_eq s hx, packSlots_eq_sum]
  push_cast
  rw [show (256 : ℕ) = 150 + 106 from rfl, sum_range_add]
  have h0 : ∑ l ∈ range 106, ((slot 40 (150 + l) x : ℕ) : ℤ) * 2 ^ s * 2 ^ (128 * (150 + l)) = 0 :=
    sum_eq_zero fun l _ ↦ by rw [slot40_eq_zero hx (by omega)]; simp
  rw [h0, add_zero]

/-! ### Rows of constant slots -/

/-- `2^127` in the first 150 slots of 128 bits. -/
def cc128 : ℕ := packSlots 128 150 fun _ ↦ 2 ^ 127

/-- The integer value of `cc128`. -/
theorem cc128_cast : (cc128 : ℤ) = ∑ l ∈ range 150, (2 : ℤ) ^ 127 * 2 ^ (128 * l) := by
  unfold cc128; rw [packSlots_eq_sum]; push_cast; rfl

/-- The row of zeros fits 150 slots of 40 bits. -/
theorem zeroRow40_lt : zeroRow40 < 2 ^ (40 * 150) := packSlots_lt fun _ _ ↦ by norm_num

/-- The slots of the row of zeros are `2^39`. -/
theorem slot_zeroRow40 {l : ℕ} (hl : l < 150) : slot 40 l zeroRow40 = 2 ^ 39 := by
  rw [zeroRow40, slot_packed_eq (fun _ _ ↦ by norm_num : ∀ k < 150, (fun _ ↦ 2 ^ 39) k < 2 ^ 40),
    ite_eq_left hl]

/-- A spread row whose scaled slots are at most `2^127` is at most `cc128`. -/
theorem le_cc128 {x : ℕ} {s : ℕ} (hx : x < 2 ^ (40 * 150))
    (hb : ∀ l < 150, ((slot 40 l x * 2 ^ s : ℕ) : ℤ) ≤ 2 ^ 127) : spreadRow s x ≤ cc128 := by
  have : (spreadRow s x : ℤ) ≤ cc128 := by
    rw [spreadRow_cast s hx, cc128_cast]
    exact sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_right (hb l (mem_range.mp hl)) (by positivity)
  exact_mod_cast this

/-- The lowest slot of a spread row scaled by `2^s`, `s ≤ 80`, is the lowest stored slot times
`2^s`. -/
theorem spreadRow_mod {s x : ℕ} (hs : s ≤ 80) (hx : x < 2 ^ (40 * 150)) :
    spreadRow s x % 2 ^ 128 = slot 40 0 x * 2 ^ s := by
  rw [spreadRow_eq s hx, show (256 : ℕ) = 255 + 1 from rfl, packSlots_succ_low,
    Nat.add_mul_mod_self_right]
  refine Nat.mod_eq_of_lt ?_
  have h1 : slot 40 0 x < 2 ^ 40 := slot_lt _ _ _
  have h2 : 2 ^ s ≤ 2 ^ 80 := Nat.pow_le_pow_right (by norm_num) hs
  calc slot 40 0 x * 2 ^ s < 2 ^ 40 * 2 ^ 80 := Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
    _ ≤ 2 ^ 128 := by norm_num

/-- `2^126` in the first 150 slots of 128 bits. -/
def oo128 : ℕ := packSlots 128 150 fun _ ↦ 2 ^ 126

/-- `1` in the first 150 slots of 128 bits. -/
def ones128 : ℕ := packSlots 128 150 fun _ ↦ 1

/-- The integer value of `ones128`. -/
theorem ones128_cast : (ones128 : ℤ) = ∑ l ∈ range 150, (2 : ℤ) ^ (128 * l) := by
  unfold ones128; rw [packSlots_eq_sum]; push_cast; simp

/-- A number with an integer expansion in nonnegative slots below `2^128` has its lowest slot as
remainder. -/
theorem mod_of_cast_eq {x : ℕ} {c : ℕ → ℤ} (hc : ∀ l < 150, 0 ≤ c l ∧ c l < 2 ^ 128)
    (hx : (x : ℤ) = ∑ l ∈ range 150, c l * 2 ^ (128 * l)) : ((x % 2 ^ 128 : ℕ) : ℤ) = c 0 := by
  have hp : x = packSlots 128 150 fun l ↦ (c l).toNat := by
    have : (x : ℤ) = (packSlots 128 150 fun l ↦ (c l).toNat : ℕ) := by
      rw [hx, packSlots_eq_sum]; push_cast
      exact sum_congr rfl fun l hl ↦ by rw [Int.toNat_of_nonneg (hc l (mem_range.mp hl)).1]
    exact_mod_cast this
  rw [hp, show (150 : ℕ) = 149 + 1 from rfl, packSlots_succ_low, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by have := (hc 0 (by norm_num)).2; omega),
    Int.toNat_of_nonneg (hc 0 (by norm_num)).1]

/-! ### The zero row and the bound check -/

/-- The packed zero data row. -/
def energyZeroData : ℕ := biasedPack 128 (25 * 150) fun _ ↦ 0

/-- The offset `2^44` in every slot. -/
def guardOffset : ℕ := packSlots 128 (25 * 150) fun _ ↦ 2 ^ 44

/-- The bits `45` to `127` of every slot. -/
def guardBits : ℕ := packSlots 128 (25 * 150) fun _ ↦ guardSlot 128 45

/-- The bit `127` of every slot. -/
def guardTop : ℕ := packSlots 128 (25 * 150) fun _ ↦ 2 ^ 127

/-- Every slot of `x + 2^44` lies in `[2^127, 2^127 + 2^45)`. -/
def dataGuard (x : ℕ) : Bool := Nat.land (Nat.add x guardOffset) guardBits == guardTop

/-- A slot whose bits `45` to `127` are those of `2^127` lies in `[2^127, 2^127 + 2^45)`. -/
theorem guard_slot {y : ℕ} (hy : y < 2 ^ 128)
    (h : Nat.land y (guardSlot 128 45) = 2 ^ 127) :
    2 ^ 127 ≤ y ∧ y < 2 ^ 127 + 2 ^ 45 := by
  have hbit : ∀ i, (y.testBit i && (decide (45 ≤ i) && decide (i < 128))) =
      (2 ^ 127 : ℕ).testBit i := fun i ↦ by
    have := congrArg (fun z ↦ z.testBit i) h
    change (y &&& guardSlot 128 45).testBit i = (2 ^ 127 : ℕ).testBit i at this
    rwa [Nat.testBit_and, testBit_guardSlot] at this
  have h127 : y.testBit 127 = true := by
    have := hbit 127
    rw [Nat.testBit_two_pow_self] at this
    simpa using this
  have hge := Nat.ge_two_pow_of_testBit h127
  refine ⟨hge, ?_⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = 2 ^ 127 + y' := ⟨y - 2 ^ 127, by omega⟩
  have hy' : y' < 2 ^ 45 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hi' : i < 127
    · have := hbit i
      rw [Nat.testBit_two_pow_add_gt hi', decide_eq_true hi, decide_eq_true (show i < 128 by omega),
        Bool.and_true, Bool.and_true] at this
      rw [this, Nat.testBit_two_pow, decide_eq_false (by omega)]
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : y' < 2 ^ 127)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  omega

end NavierStokes.Nonuniqueness.Determinant
