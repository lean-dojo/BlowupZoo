/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.DataRows
public import NavierStokes.Nonuniqueness.Determinant.ResidualRowsSpec
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# The values of the data rows of the even residual kernel

Slot `150 a + l` of the data row `evenDataFast src m` holds, as a signed slot of `128` bits, the
entry `evDataInt a src l m` on the grid `2^-37` (`signedSlot_evenDataFast`): the radial numerator
of the stored field `a` at `(m, l)` scaled from its precision to `2^37` (`evRadialAt`), the doubled
polar stencil `6 h_m + (2m+1) h_{m-1} - (2m+3) h_{m+1}` of the halves `h` of the radial entries
(`evStencilAt`), the swirl entries and the negated pressure entries. The rows of the table hold
minus `2^7` times its coefficients on the grid `2^-30` (`signedSlot_evenPDataFast`).
-/

@[expose] public section

set_option exponentiation.threshold 20000

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank Finset

/-- For `a < 19`, the natural-index table selector is the corresponding stored even table, so its
fallback is irrelevant on the certified field range. -/
theorem evenTablesN_eq {a : ℕ} (ha : a < 19) : evenTablesN a = storedEvenTables ⟨a, ha⟩ := by
  interval_cases a <;> rfl

/-- The nineteen stored even tables have radial precisions 33–35, swirl precisions 34–36 and
pressure precisions 29–32, making their shifts to scale `2^37` nonnegative. -/
theorem storedEvenTables_precision (j : Fin 19) :
    33 ≤ (storedEvenTables j).radialPrecision ∧ (storedEvenTables j).radialPrecision ≤ 35 ∧
      34 ≤ (storedEvenTables j).swirlPrecision ∧ (storedEvenTables j).swirlPrecision ≤ 36 ∧
      29 ≤ (storedEvenTables j).pressurePrecision ∧
        (storedEvenTables j).pressurePrecision ≤ 32 := by
  revert j
  decide

/-! ### The entries -/

/-- The radial numerator of field `a` at `(m, l)` at the precision `2^37`, zero outside. -/
def evRadialAt (a l m : ℕ) : ℤ :=
  if h : a < 19 ∧ m < 300 ∧ l < 150 then
    (storedEvenTables ⟨a, h.1⟩).radialNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩ *
      2 ^ (37 - (storedEvenTables ⟨a, h.1⟩).radialPrecision)
  else 0

/-- Half the radial entry, at the precision `2^36`. -/
def evRadialHalf (a l m : ℕ) : ℤ :=
  if h : a < 19 ∧ m < 300 ∧ l < 150 then
    (storedEvenTables ⟨a, h.1⟩).radialNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩ *
      2 ^ (37 - (storedEvenTables ⟨a, h.1⟩).radialPrecision - 1)
  else 0

/-- The swirl numerator of field `a` at `(m, l)` at the precision `2^37`, zero outside. -/
def evSwirlAt (a l m : ℕ) : ℤ :=
  if h : a < 19 ∧ m < 300 ∧ l < 150 then
    (storedEvenTables ⟨a, h.1⟩).swirlNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩ *
      2 ^ (37 - (storedEvenTables ⟨a, h.1⟩).swirlPrecision)
  else 0

/-- The pressure numerator of field `a` at `(m, l)` at the precision `2^37`, zero outside. -/
def evPressureAt (a l m : ℕ) : ℤ :=
  if h : a < 19 ∧ m < 300 ∧ l < 150 then
    (storedEvenTables ⟨a, h.1⟩).pressureNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩ *
      2 ^ (37 - (storedEvenTables ⟨a, h.1⟩).pressurePrecision)
  else 0

/-- The doubled polar stencil of the radial entries of field `a`. -/
def evStencilAt (a l m : ℕ) : ℤ :=
  6 * evRadialHalf a l m + (2 * m + 1) * (if 0 < m then evRadialHalf a l (m - 1) else 0) -
    (2 * m + 3) * evRadialHalf a l (m + 1)

/-- The data entry of the source `src < 4`, field `a`, angular index `l`, radial index `m`. -/
def evDataInt (a src l m : ℕ) : ℤ :=
  match src with
  | 0 => evRadialAt a l m
  | 1 => evStencilAt a l m
  | 2 => evSwirlAt a l m
  | _ => -evPressureAt a l m

/-- Each even radial integer is twice its half-integer representative, including zero-padded
indices; this preserves integrality of the doubled divergence stencil. -/
theorem evRadialAt_eq_two_mul (a l m : ℕ) : evRadialAt a l m = 2 * evRadialHalf a l m := by
  unfold evRadialAt evRadialHalf
  split_ifs with h
  · have hp := (storedEvenTables_precision ⟨a, h.1⟩).2.1
    have e : (2 : ℤ) ^ (37 - (storedEvenTables ⟨a, h.1⟩).radialPrecision) =
        2 * 2 ^ (37 - (storedEvenTables ⟨a, h.1⟩).radialPrecision - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    ring
  · rfl

/-- Every half-scaled radial integer has magnitude at most `2^33`, combining the stored numerator
bound with its precision shift and zero padding. -/
theorem abs_evRadialHalf_le (a l m : ℕ) : |evRadialHalf a l m| ≤ 2 ^ 33 := by
  unfold evRadialHalf
  split_ifs with h
  · have hn := natAbs_storedEvenRadialNumerator_le ⟨a, h.1⟩ ⟨m, h.2.1⟩ ⟨l, h.2.2⟩
    have hp := (storedEvenTables_precision ⟨a, h.1⟩).1
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (37 - _ - 1))]
    have h1 : |(storedEvenTables ⟨a, h.1⟩).radialNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩| ≤ 2 ^ 30 := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hn
    have h2 : (2 : ℤ) ^ (37 - (storedEvenTables ⟨a, h.1⟩).radialPrecision - 1) ≤ 2 ^ 3 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2 : ℤ) ^ 30 * 2 ^ 3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 ^ 33 := by norm_num
  · simp

/-- The radial integers at scale `2^37` have magnitude at most `2^34`, twice the bound for their
half-integer representatives. -/
theorem abs_evRadialAt_le (a l m : ℕ) : |evRadialAt a l m| ≤ 2 ^ 34 := by
  rw [evRadialAt_eq_two_mul, abs_mul, abs_two]
  have := abs_evRadialHalf_le a l m
  linarith

/-- The rescaled swirl integers have magnitude at most `2^31`, using the stored 28-bit numerator
bound and at most three shift bits. -/
theorem abs_evSwirlAt_le (a l m : ℕ) : |evSwirlAt a l m| ≤ 2 ^ 31 := by
  unfold evSwirlAt
  split_ifs with h
  · have hn := natAbs_storedEvenSwirlNumerator_le ⟨a, h.1⟩ ⟨m, h.2.1⟩ ⟨l, h.2.2⟩
    have hp := (storedEvenTables_precision ⟨a, h.1⟩).2.2.1
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (37 - _))]
    have h1 : |(storedEvenTables ⟨a, h.1⟩).swirlNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩| ≤ 2 ^ 28 := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hn
    have h2 : (2 : ℤ) ^ (37 - (storedEvenTables ⟨a, h.1⟩).swirlPrecision) ≤ 2 ^ 3 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2 : ℤ) ^ 28 * 2 ^ 3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 ^ 31 := by norm_num
  · simp

/-- The rescaled pressure integers have magnitude at most `2^36`, using the stored 28-bit numerator
bound and at most eight shift bits. -/
theorem abs_evPressureAt_le (a l m : ℕ) : |evPressureAt a l m| ≤ 2 ^ 36 := by
  unfold evPressureAt
  split_ifs with h
  · have hn := natAbs_storedEvenPressureNumerator_le ⟨a, h.1⟩ ⟨m, h.2.1⟩ ⟨l, h.2.2⟩
    have hp := (storedEvenTables_precision ⟨a, h.1⟩).2.2.2.2.1
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (37 - _))]
    have h1 : |(storedEvenTables ⟨a, h.1⟩).pressureNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩| ≤ 2 ^ 28 := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hn
    have h2 : (2 : ℤ) ^ (37 - (storedEvenTables ⟨a, h.1⟩).pressurePrecision) ≤ 2 ^ 8 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2 : ℤ) ^ 28 * 2 ^ 8 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 ^ 36 := by norm_num
  · simp

/-- The doubled three-term polar divergence stencil has magnitude at most `2^44`; radial zero
padding controls the last and all subsequent modes. -/
theorem abs_evStencilAt_le {a l m : ℕ} : |evStencilAt a l m| ≤ 2 ^ 44 := by
  -- Past the last radial index every radial term vanishes.
  rcases Nat.lt_or_ge 300 m with hm | hm
  · have hz : ∀ n, 300 ≤ n → evRadialHalf a l n = 0 := fun n hn ↦ by
      unfold evRadialHalf
      split_ifs with h
      · exact absurd h.2.1 (by omega)
      · rfl
    unfold evStencilAt
    rw [hz m (by omega), hz (m + 1) (by omega), ite_eq_left (by omega), hz (m - 1) (by omega)]
    norm_num
  unfold evStencilAt
  have h0 := abs_evRadialHalf_le a l m
  have h2 := abs_evRadialHalf_le a l (m + 1)
  have h1 : |(if 0 < m then evRadialHalf a l (m - 1) else 0)| ≤ 2 ^ 33 := by
    split_ifs
    · exact abs_evRadialHalf_le _ _ _
    · simp
  have hm' : (m : ℤ) ≤ 300 := by exact_mod_cast hm
  have hm0 : (0 : ℤ) ≤ m := by positivity
  rw [abs_le] at h0 h1 h2 ⊢
  constructor <;> nlinarith

/-- All four even field-data sources have integer magnitudes at most `2^44`, including the
overwritten polar stencil and signed pressure source. -/
theorem abs_evDataInt_le {a src l m : ℕ} (hs : src < 4) :
    |evDataInt a src l m| ≤ 2 ^ 44 := by
  interval_cases src
  · exact (abs_evRadialAt_le a l m).trans (by norm_num)
  · exact abs_evStencilAt_le
  · exact (abs_evSwirlAt_le a l m).trans (by norm_num)
  · change |-evPressureAt a l m| ≤ 2 ^ 44
    rw [abs_neg]; exact (abs_evPressureAt_le a l m).trans (by norm_num)

/-! ### Stored rows spread to 128 bits -/

/-- The encoded zero row occupies exactly 150 available 32-bit slots, with no higher bits. -/
theorem zeroRow32_lt : zeroRow32 < 2 ^ (32 * 150) := packSlots_lt fun _ _ ↦ by norm_num

/-- Each of the 150 slots of the encoded zero row equals bias `2^31`, hence decodes to zero. -/
theorem slot_zeroRow32 {l : ℕ} (hl : l < 150) : slot 32 l zeroRow32 = 2 ^ 31 := by
  rw [zeroRow32, slot_packed_eq (fun _ _ ↦ by norm_num : ∀ k < 150, (fun _ ↦ 2 ^ 31) k < 2 ^ 32),
    ite_eq_left hl]

/-- Every extracted radial row fits in 150 32-bit slots, including the encoded-zero fallback beyond
the stored radial range. -/
theorem evRowR_lt (a m : ℕ) : evRowR a m < 2 ^ (32 * 150) := by
  unfold evRowR; split_ifs
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact zeroRow32_lt

/-- Every extracted swirl row fits in 150 32-bit slots, including its zero-padding fallback. -/
theorem evRowS_lt (a m : ℕ) : evRowS a m < 2 ^ (32 * 150) := by
  unfold evRowS; split_ifs
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact zeroRow32_lt

/-- Every extracted pressure row fits in 150 32-bit slots, including its zero-padding fallback. -/
theorem evRowP_lt (a m : ℕ) : evRowP a m < 2 ^ (32 * 150) := by
  unfold evRowP; split_ifs
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact zeroRow32_lt

/-- The previous radial row fits in 150 32-bit slots, with an encoded zero row at the lower
endpoint. -/
theorem evRowRPrev_lt (a m : ℕ) : evRowRPrev a m < 2 ^ (32 * 150) := by
  unfold evRowRPrev; split_ifs
  · exact zeroRow32_lt
  · exact evRowR_lt _ _

/-- Spreading a row of 150 slots of 32 bits. -/
theorem evSpread_eq (s : ℕ) {x : ℕ} (hx : x < 2 ^ (32 * 150)) :
    evSpread s x = packSlots 128 256 fun l ↦ slot 32 l x * 2 ^ s := by
  have hx' : x < 2 ^ (32 * 2 ^ 8) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
    (by norm_num))
  have hpack := packSlots_slot hx'
  unfold evSpread
  conv_lhs => rw [← hpack]
  rw [spread_packSlots (by norm_num) (fun k ↦ slot_lt _ _ _),
    Nat.mul_eq, Nat.mul_comm, mul_packSlots]
  simp only [Nat.mul_comm (2 ^ s)]
  rfl

/-- A value fitting in 150 32-bit slots has zero slots at every index at least 150, allowing a wider
spreading capacity without extra coefficients. -/
theorem slot32_eq_zero {x : ℕ} (hx : x < 2 ^ (32 * 150)) {l : ℕ} (hl : 150 ≤ l) :
    slot 32 l x = 0 := by
  rw [slot_eq, Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
    (by omega))), Nat.zero_mod]

/-- The integer value of a spread row: the first 150 slots. -/
theorem evSpread_cast (s : ℕ) {x : ℕ} (hx : x < 2 ^ (32 * 150)) :
    (evSpread s x : ℤ) = ∑ l ∈ range 150, ((slot 32 l x * 2 ^ s : ℕ) : ℤ) * 2 ^ (128 * l) := by
  rw [evSpread_eq s hx, packSlots_eq_sum]
  push_cast
  rw [show (256 : ℕ) = 150 + 106 from rfl, sum_range_add]
  have h0 : ∑ l ∈ range 106, ((slot 32 (150 + l) x : ℕ) : ℤ) * 2 ^ s * 2 ^ (128 * (150 + l)) = 0 :=
    sum_eq_zero fun l _ ↦ by rw [slot32_eq_zero hx (by omega)]; simp
  rw [h0, add_zero]

/-- The radial row slots at the shift `s`: the numerators at `2^(prec + s)` plus `2^(31 + s)`. -/
private theorem slot_evRowR_gen {a : ℕ} (ha : a < 19) {l : ℕ} (hl : l < 150) (m s : ℕ) :
    ((slot 32 l (evRowR a m) * 2 ^ s : ℕ) : ℤ) =
      (if h : m < 300 then (storedEvenTables ⟨a, ha⟩).radialNumerator ⟨m, h⟩ ⟨l, hl⟩ * 2 ^ s
        else 0) + 2 ^ (31 + s) := by
  unfold evRowR
  rw [evenTablesN_eq ha]
  by_cases hm : m < 300
  · rw [ite_eq_left hm, dite_eq_left hm, slot_mod_two_pow (w := 32) (m := 150) hl]
    have hg := Binary64WordTree.getNat_eq_get (storedEvenTables ⟨a, ha⟩).radial ⟨m, hm⟩
    simp only at hg
    rw [hg, StoredTables.radialNumerator, signedSlot, slotBias_succ 31, pow_add]
    push_cast
    ring
  · rw [ite_eq_right hm, dite_eq_right hm, slot_zeroRow32 hl, pow_add]
    push_cast
    ring

/-- For a stored field and angular column below 150, the precision-shifted radial slot is the
scale-`2^37` radial integer plus the correspondingly shifted 32-bit bias. -/
theorem slot_evRowR {a : ℕ} (ha : a < 19) {l : ℕ} (hl : l < 150) (m : ℕ) :
    ((slot 32 l (evRowR a m) * 2 ^ evShR a : ℕ) : ℤ) = evRadialAt a l m + 2 ^ (31 + evShR a) := by
  rw [slot_evRowR_gen ha hl m]
  unfold evRadialAt evShR
  rw [evenTablesN_eq ha]
  by_cases hm : m < 300
  · rw [dite_eq_left hm, dite_eq_left (show a < 19 ∧ m < 300 ∧ l < 150 from ⟨ha, hm, hl⟩)]
  · rw [dite_eq_right hm, dite_eq_right fun h ↦ hm h.2.1]

/-- Shifting a radial slot by one fewer bit gives its half-integer representative plus the shifted
bias, without an integer division step. -/
theorem slot_evRowR_half {a : ℕ} (ha : a < 19) {l : ℕ} (hl : l < 150) (m : ℕ) :
    ((slot 32 l (evRowR a m) * 2 ^ (evShR a - 1) : ℕ) : ℤ) =
      evRadialHalf a l m + 2 ^ (31 + (evShR a - 1)) := by
  rw [slot_evRowR_gen ha hl m]
  unfold evRadialHalf evShR
  rw [evenTablesN_eq ha]
  by_cases hm : m < 300
  · rw [dite_eq_left hm, dite_eq_left (show a < 19 ∧ m < 300 ∧ l < 150 from ⟨ha, hm, hl⟩)]
  · rw [dite_eq_right hm, dite_eq_right fun h ↦ hm h.2.1]

/-- The precision-shifted swirl slot is its scale-`2^37` integer plus the shifted 32-bit bias,
including zero-padded radial modes. -/
theorem slot_evRowS {a : ℕ} (ha : a < 19) {l : ℕ} (hl : l < 150) (m : ℕ) :
    ((slot 32 l (evRowS a m) * 2 ^ evShS a : ℕ) : ℤ) = evSwirlAt a l m + 2 ^ (31 + evShS a) := by
  unfold evRowS evSwirlAt evShS
  rw [evenTablesN_eq ha]
  by_cases hm : m < 300
  · rw [ite_eq_left hm, dite_eq_left (show a < 19 ∧ m < 300 ∧ l < 150 from ⟨ha, hm, hl⟩),
      slot_mod_two_pow (w := 32) (m := 150) hl]
    have hg := Binary64WordTree.getNat_eq_get (storedEvenTables ⟨a, ha⟩).swirl ⟨m, hm⟩
    simp only at hg
    rw [hg, StoredTables.swirlNumerator, signedSlot, slotBias_succ 31, pow_add]
    push_cast
    ring
  · rw [ite_eq_right hm, dite_eq_right fun h ↦ hm h.2.1, slot_zeroRow32 hl, pow_add]
    push_cast
    ring

/-- The precision-shifted pressure slot is its scale-`2^37` integer plus the shifted 32-bit bias;
the paper-pressure sign is applied later. -/
theorem slot_evRowP {a : ℕ} (ha : a < 19) {l : ℕ} (hl : l < 150) (m : ℕ) :
    ((slot 32 l (evRowP a m) * 2 ^ evShP a : ℕ) : ℤ) =
      evPressureAt a l m + 2 ^ (31 + evShP a) := by
  unfold evRowP evPressureAt evShP
  rw [evenTablesN_eq ha]
  by_cases hm : m < 300
  · rw [ite_eq_left hm, dite_eq_left (show a < 19 ∧ m < 300 ∧ l < 150 from ⟨ha, hm, hl⟩),
      slot_mod_two_pow (w := 32) (m := 150) hl]
    have hg := Binary64WordTree.getNat_eq_get (storedEvenTables ⟨a, ha⟩).pressure ⟨m, hm⟩
    simp only at hg
    rw [hg, StoredTables.pressureNumerator, signedSlot, slotBias_succ 31, pow_add]
    push_cast
    ring
  · rw [ite_eq_right hm, dite_eq_right fun h ↦ hm h.2.1, slot_zeroRow32 hl, pow_add]
    push_cast
    ring

/-- Stored even radial rows require between two and four shift bits to reach scale `2^37`, leaving
at least one bit for their half-integer representation. -/
theorem evShR_le {a : ℕ} (ha : a < 19) : 2 ≤ evShR a ∧ evShR a ≤ 4 := by
  have := storedEvenTables_precision ⟨a, ha⟩
  unfold evShR; rw [evenTablesN_eq ha]; omega

/-- Stored even swirl rows require between one and three shift bits to reach scale `2^37`. -/
theorem evShS_le {a : ℕ} (ha : a < 19) : 1 ≤ evShS a ∧ evShS a ≤ 3 := by
  have := storedEvenTables_precision ⟨a, ha⟩
  unfold evShS; rw [evenTablesN_eq ha]; omega

/-- Stored even pressure rows require between five and eight shift bits to reach scale `2^37`. -/
theorem evShP_le {a : ℕ} (ha : a < 19) : 5 ≤ evShP a ∧ evShP a ≤ 8 := by
  have := storedEvenTables_precision ⟨a, ha⟩
  unfold evShP; rw [evenTablesN_eq ha]; omega

/-! ### The segments -/

/-- The 150-slot constant row is the integer positional sum with common coefficient `c` and base
`2^128`. -/
theorem constSlots128_cast (c : ℕ) :
    (constSlots 128 150 c : ℤ) = ∑ l ∈ range 150, (c : ℤ) * 2 ^ (128 * l) := by
  rw [constSlots_eq (by norm_num), packSlots_eq_sum]; push_cast; rfl

private theorem cast_le_of_sum {x y : ℕ} {f g : ℕ → ℤ} (hx : (x : ℤ) = ∑ l ∈ range 150, f l)
    (hy : (y : ℤ) = ∑ l ∈ range 150, g l) (h : ∀ l < 150, f l ≤ g l) : x ≤ y := by
  have : (x : ℤ) ≤ y := by
    rw [hx, hy]; exact sum_le_sum fun l hl ↦ h l (mem_range.mp hl)
  exact_mod_cast this

/-- A stored radial segment is the base-`2^128` positional sum of its 150 rescaled radial integers,
each offset by `2^127`. -/
theorem evSeg0_cast {a : ℕ} (ha : a < 19) (m : ℕ) :
    (evSeg0 a m : ℤ) = ∑ l ∈ range 150, (evRadialAt a l m + 2 ^ 127) * 2 ^ (128 * l) := by
  have hs := evShR_le ha
  unfold evSeg0
  rw [Nat.add_eq, Nat.cast_add, evSpread_cast _ (evRowR_lt a m), constSlots128_cast,
    Nat.sub_eq, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega)), ← sum_add_distrib]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [slot_evRowR ha (mem_range.mp hl) m]
  push_cast
  ring

/-- A stored swirl segment is the base-`2^128` positional sum of its 150 rescaled swirl integers,
each offset by `2^127`. -/
theorem evSeg2_cast {a : ℕ} (ha : a < 19) (m : ℕ) :
    (evSeg2 a m : ℤ) = ∑ l ∈ range 150, (evSwirlAt a l m + 2 ^ 127) * 2 ^ (128 * l) := by
  have hs := evShS_le ha
  unfold evSeg2
  rw [Nat.add_eq, Nat.cast_add, evSpread_cast _ (evRowS_lt a m), constSlots128_cast,
    Nat.sub_eq, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega)), ← sum_add_distrib]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [slot_evRowS ha (mem_range.mp hl) m]
  push_cast
  ring

/-- A stored pressure segment contains the negated rescaled pressure integers with bias `2^127`; the
coefficient bound ensures that natural subtraction does not truncate. -/
theorem evSeg3_cast {a : ℕ} (ha : a < 19) (m : ℕ) :
    (evSeg3 a m : ℤ) = ∑ l ∈ range 150, (-evPressureAt a l m + 2 ^ 127) * 2 ^ (128 * l) := by
  have hs := evShP_le ha
  have hc : ((Nat.add (2 ^ 127) (2 ^ (31 + evShP a)) : ℕ) : ℤ) = 2 ^ 127 + 2 ^ (31 + evShP a) := by
    push_cast; rfl
  have hval : ∀ l < 150, ((slot 32 l (evRowP a m) * 2 ^ evShP a : ℕ) : ℤ) ≤
      ((Nat.add (2 ^ 127) (2 ^ (31 + evShP a)) : ℕ) : ℤ) := fun l hl ↦ by
    rw [slot_evRowP ha hl m, hc]
    have h1 := abs_le.mp (abs_evPressureAt_le a l m)
    linarith
  have hle : evSpread (evShP a) (evRowP a m) ≤
      constSlots 128 150 (Nat.add (2 ^ 127) (2 ^ (31 + evShP a))) :=
    cast_le_of_sum (evSpread_cast _ (evRowP_lt a m)) (constSlots128_cast _)
      fun l hl ↦ mul_le_mul_of_nonneg_right (hval l hl) (by positivity)
  unfold evSeg3
  rw [Nat.sub_eq, Nat.cast_sub hle, evSpread_cast _ (evRowP_lt a m), constSlots128_cast,
    ← sum_sub_distrib]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [slot_evRowP ha (mem_range.mp hl) m, hc]
  ring

/-- The shifted previous radial slot gives the preceding half-integer radial coefficient, taking
that coefficient to be zero at mode zero and preserving the shifted bias. -/
theorem slot_evRowRPrev_half {a : ℕ} (ha : a < 19) {l : ℕ} (hl : l < 150) (m : ℕ) :
    ((slot 32 l (evRowRPrev a m) * 2 ^ (evShR a - 1) : ℕ) : ℤ) =
      (if 0 < m then evRadialHalf a l (m - 1) else 0) + 2 ^ (31 + (evShR a - 1)) := by
  unfold evRowRPrev
  by_cases hm : m = 0
  · rw [ite_eq_left hm, ite_eq_right (by omega), slot_zeroRow32 hl, pow_add]; push_cast; ring
  · rw [ite_eq_right hm, ite_eq_left (by omega)]; exact slot_evRowR_half ha hl _

/-- The polar segment encodes the doubled three-term divergence stencil with bias `2^127`, including
its endpoint conventions and the cancellation of intermediate biases. -/
theorem evSeg1_cast {a : ℕ} (ha : a < 19) {m : ℕ} :
    (evSeg1 a m : ℤ) = ∑ l ∈ range 150, (evStencilAt a l m + 2 ^ 127) * 2 ^ (128 * l) := by
  have hs := evShR_le ha
  set s := evShR a
  have h2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hc : ((Nat.sub (2 ^ 127) (2 ^ (32 + s)) : ℕ) : ℤ) = 2 ^ 127 - 2 ^ (32 + s) := by
    rw [Nat.sub_eq, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]; push_cast; rfl
  set A := Nat.add (Nat.add (Nat.mul 3 (evSpread s (evRowR a m)))
      (Nat.mul (2 * m + 1) (evSpread (s - 1) (evRowRPrev a m))))
    (constSlots 128 150 (Nat.sub (2 ^ 127) (2 ^ (32 + s))))
  set B := Nat.mul (2 * m + 3) (evSpread (s - 1) (evRowR a (m + 1)))
  have hA : (A : ℤ) = ∑ l ∈ range 150, (3 * (evRadialAt a l m + 2 ^ (31 + s)) +
      (2 * m + 1) * ((if 0 < m then evRadialHalf a l (m - 1) else 0) + 2 ^ (31 + (s - 1))) +
      (2 ^ 127 - 2 ^ (32 + s))) * 2 ^ (128 * l) := by
    simp only [A, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
    rw [evSpread_cast _ (evRowR_lt a m), evSpread_cast _ (evRowRPrev_lt a m), constSlots128_cast,
      mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [slot_evRowR ha (mem_range.mp hl) m, slot_evRowRPrev_half ha (mem_range.mp hl) m, hc]
    push_cast
    ring
  have hB : (B : ℤ) = ∑ l ∈ range 150, (2 * m + 3) *
      (evRadialHalf a l (m + 1) + 2 ^ (31 + (s - 1))) * 2 ^ (128 * l) := by
    simp only [B, Nat.mul_eq, Nat.cast_mul]
    rw [evSpread_cast _ (evRowR_lt a (m + 1)), mul_sum]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [slot_evRowR_half ha (mem_range.mp hl) (m + 1)]
    push_cast
    ring
  have hterm : ∀ l, 3 * (evRadialAt a l m + 2 ^ (31 + s)) +
      (2 * (m : ℤ) + 1) * ((if 0 < m then evRadialHalf a l (m - 1) else 0) + 2 ^ (31 + (s - 1))) +
      (2 ^ 127 - 2 ^ (32 + s)) - (2 * m + 3) * (evRadialHalf a l (m + 1) + 2 ^ (31 + (s - 1))) =
      evStencilAt a l m + 2 ^ 127 := fun l ↦ by
    unfold evStencilAt
    rw [evRadialAt_eq_two_mul]
    have e1 : (2 : ℤ) ^ (31 + s) = 2 * 2 ^ (31 + (s - 1)) := by
      rw [← pow_succ']; congr 1; omega
    have e2 : (2 : ℤ) ^ (32 + s) = 4 * 2 ^ (31 + (s - 1)) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [e1, e2]
    ring
  have hle : B ≤ A := by
    have : (B : ℤ) ≤ A := by
      rw [hA, hB, ← sub_nonneg, ← sum_sub_distrib]
      refine sum_nonneg fun l _ ↦ ?_
      rw [show ∀ x y z : ℤ, x * z - y * z = (x - y) * z from fun _ _ _ ↦ by ring, hterm l]
      have h1 := abs_le.mp (abs_evStencilAt_le (a := a) (l := l) (m := m))
      exact mul_nonneg (by linarith) (by positivity)
    exact_mod_cast this
  unfold evSeg1
  change ((A - B : ℕ) : ℤ) = _
  rw [Nat.cast_sub hle, hA, hB, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [show ∀ x y z : ℤ, x * z - y * z = (x - y) * z from fun _ _ _ ↦ by ring, hterm l]

/-! ### The data rows -/

/-- Source 0 selects the radial segment, whose slots contain the rescaled radial coefficients. -/
theorem evSegOf_zero (a m : ℕ) : evSegOf 0 a m = evSeg0 a m := by
  unfold evSegOf; rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true]

/-- Source 1 selects the polar divergence-stencil segment rather than the stored polar coefficient
array. -/
theorem evSegOf_one (a m : ℕ) : evSegOf 1 a m = evSeg1 a m := by
  unfold evSegOf
  rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false, show Nat.beq 1 1 = true from rfl,
    Bool.cond_true]

/-- Source 2 selects the rescaled swirl segment. -/
theorem evSegOf_two (a m : ℕ) : evSegOf 2 a m = evSeg2 a m := by
  unfold evSegOf
  rw [show Nat.beq 2 0 = false from rfl, Bool.cond_false, show Nat.beq 2 1 = false from rfl,
    Bool.cond_false, show Nat.beq 2 2 = true from rfl, Bool.cond_true]

/-- Source 3 selects the negated pressure segment, matching the paper-pressure convention. -/
theorem evSegOf_three (a m : ℕ) : evSegOf 3 a m = evSeg3 a m := by
  unfold evSegOf
  rw [show Nat.beq 3 0 = false from rfl, Bool.cond_false, show Nat.beq 3 1 = false from rfl,
    Bool.cond_false, show Nat.beq 3 2 = false from rfl, Bool.cond_false]

/-- For the four field-data sources and stored fields, the selected segment is the positional sum of
`evDataInt` entries with the common 128-bit signed bias. -/
theorem evSegOf_cast {src : ℕ} (hs : src < 4) {a : ℕ} (ha : a < 19) {m : ℕ} :
    (evSegOf src a m : ℤ) = ∑ l ∈ range 150, (evDataInt a src l m + 2 ^ 127) * 2 ^ (128 * l) := by
  have e0 : ∀ l, evDataInt a 0 l m = evRadialAt a l m := fun _ ↦ rfl
  have e1 : ∀ l, evDataInt a 1 l m = evStencilAt a l m := fun _ ↦ rfl
  have e2 : ∀ l, evDataInt a 2 l m = evSwirlAt a l m := fun _ ↦ rfl
  have e3 : ∀ l, evDataInt a 3 l m = -evPressureAt a l m := fun _ ↦ rfl
  interval_cases src
  · rw [evSegOf_zero, evSeg0_cast ha m]; simp only [e0]
  · rw [evSegOf_one, evSeg1_cast ha]; simp only [e1]
  · rw [evSegOf_two, evSeg2_cast ha m]; simp only [e2]
  · rw [evSegOf_three, evSeg3_cast ha m]; simp only [e3]

private theorem fits_evDataInt {a src l m : ℕ} (hs : src < 4) :
    FitsSlot 128 (evDataInt a src l m) := by
  have h := abs_le.mp (abs_evDataInt_le (a := a) (l := l) (m := m) hs)
  constructor <;> rw [slotBias_succ 127] <;> push_cast <;> linarith [h.1, h.2]

/-- The selected segment is exactly the biased packing of its 150 source integers; the source bounds
establish that every entry fits its 128-bit slot. -/
theorem evSegOf_eq {src : ℕ} (hs : src < 4) {a : ℕ} (ha : a < 19) {m : ℕ} :
    evSegOf src a m = biasedPack 128 150 fun l ↦ evDataInt a src l m := by
  have : (evSegOf src a m : ℤ) = (biasedPack 128 150 fun l ↦ evDataInt a src l m : ℕ) := by
    rw [evSegOf_cast hs ha, biasedPack, packSlots_eq_sum, Nat.cast_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Nat.cast_mul, encodeSlot_of_fits (fits_evDataInt hs), slotBias_succ 127]
    push_cast; ring
  exact_mod_cast this

/-- **The data rows.** Every signed slot of `evenDataFast src m` is a data entry. -/
theorem signedSlot_evenDataFast {src : ℕ} {a l : ℕ} (ha : a < 19) (hl : l < 150) {m : ℕ} :
    signedSlot 128 (150 * a + l) (evenDataFast src m) = evDataInt a src l m := by
  have key : ∀ src < 4,
      signedSlot 128 (150 * a + l) (evenDataFast src m) = evDataInt a src l m := by
    intro src hs
    rw [signedSlot, ← slot_slot_mul hl, evenDataFast,
      slot_packed_eq (f := fun a ↦ evSegOf src a m) (fun a' ha' ↦ by
        rw [evSegOf_eq hs (by omega)]; exact biasedPack_lt _ _ _),
      ite_eq_left ha, ← signedSlot, evSegOf_eq hs ha]
    exact signedSlot_biasedPack (f := fun l ↦ evDataInt a src l m) hl (fits_evDataInt hs)
  rcases Nat.lt_or_ge src 4 with hs | hs
  · exact key src hs
  -- Every source `src ≥ 4` reads the same row and data as source `3`.
  obtain ⟨k, rfl⟩ : ∃ k, src = k + 4 := ⟨src - 4, by omega⟩
  have hseg : ∀ a', evSegOf (k + 4) a' m = evSegOf 3 a' m := fun _ ↦ rfl
  have h1 : evenDataFast (k + 4) m = evenDataFast 3 m := by simp only [evenDataFast, hseg]
  have h2 : evDataInt a (k + 4) l m = evDataInt a 3 l m := rfl
  rw [h1, h2]
  exact key 3 (by norm_num)

/-! ### The rows of the table -/

/-- Each valid intermediate-table row fits in 2850 slots of width 25, covering all nineteen fields
and 150 angular columns. -/
theorem intermediateTableRow_lt (k : Fin 3) {m : ℕ} (hm : m < 301) :
    intermediateTableRow k m < 2 ^ (25 * 2850) := by
  have h : ∀ t : Binary64WordTree 301, (∀ i : Fin 301, t.get i < 2 ^ (25 * 2850)) →
      t.getNat m < 2 ^ (25 * 2850) := fun t ht ↦ by
    rw [show m = (⟨m, hm⟩ : Fin 301).val from rfl, Binary64WordTree.getNat_eq_get]
    exact ht _
  have hl : ∀ (d x : ℕ) (i : Fin 301),
      (Binary64WordTree.ofPackedSlots (25 * 2850) d 301 x).get i < 2 ^ (25 * 2850) :=
    fun d x i ↦ by rw [Binary64WordTree.get_ofPackedSlots]; exact slot_lt _ _ _
  unfold intermediateTableRow
  -- The branch is selected and the table unfolded by rewriting: leaving both to unification makes
  -- the kernel rebuild the table from its literal, which does not end when the bodies of Mathlib's
  -- definitions are visible.
  cases Nat.beq k.val 0
  · cases Nat.beq k.val 1
    · rw [Bool.cond_false, Bool.cond_false, intermediateTableRows2]
      exact h _ (hl _ _)
    · rw [Bool.cond_false, Bool.cond_true, intermediateTableRows1]
      exact h _ (hl _ _)
  · rw [Bool.cond_true, intermediateTableRows0]
    exact h _ (hl _ _)

/-- **The rows of the table.** Every signed slot of `evenPDataFast c m` is minus `2^7` times the
coefficient of the table. -/
theorem signedSlot_evenPDataFast (c : ℕ) {m : ℕ} (hm : m < 301) {t : ℕ}
    (ht : t < 2850) :
    signedSlot 128 t (evenPDataFast c m) =
      -(2 ^ 7 * signedSlot 25 t (intermediateTableRow (Fin.ofNat 3 c) m)) := by
  set x := intermediateTableRow (Fin.ofNat 3 c) m
  have hx : x < 2 ^ (25 * 2850) := intermediateTableRow_lt _ hm
  have hsp := NavierStokes.Nonuniqueness.Determinant.ResidualKernel.spread_eq_packSlots
    (w := 25) (W := 128) (p := 12) (by norm_num) (by norm_num) hx
  have hsl : ∀ q < 2850, slot 25 q x * 2 ^ 7 ≤ 2 ^ 127 + 2 ^ 31 := fun q _ ↦ by
    have := slot_lt 25 q x; omega
  have hprod : spread 25 128 12 x * 2 ^ 7 = packSlots 128 2850 fun q ↦ slot 25 q x * 2 ^ 7 := by
    rw [hsp, Nat.mul_comm, mul_packSlots]
    simp only [Nat.mul_comm (2 ^ 7)]
  have hf : ∀ q < 2850, 2 ^ 127 + 2 ^ 31 - slot 25 q x * 2 ^ 7 < 2 ^ 128 := fun q _ ↦ by
    have : 2 ^ 127 + 2 ^ 31 < 2 ^ 128 := by norm_num
    omega
  have e : constSlots 128 2850 (2 ^ 127 + 2 ^ 31) - spread 25 128 12 x * 2 ^ 7 =
      packSlots 128 2850 fun q ↦ 2 ^ 127 + 2 ^ 31 - slot 25 q x * 2 ^ 7 := by
    rw [hprod, constSlots_eq (by norm_num)]
    exact packSlots_sub (fun q hq ↦ hsl q hq)
  have hs : slot 128 t (constSlots 128 2850 (2 ^ 127 + 2 ^ 31) - spread 25 128 12 x * 2 ^ 7) =
      2 ^ 127 + 2 ^ 31 - slot 25 t x * 2 ^ 7 := by
    rw [e, slot_packed_eq hf, ite_eq_left ht]
  have h1 := slot_lt 25 t x
  unfold evenPDataFast
  rw [Nat.sub_eq, Nat.mul_eq]
  change ((slot 128 t (constSlots 128 2850 (2 ^ 127 + 2 ^ 31) - spread 25 128 12 x * 2 ^ 7) : ℤ) -
    slotBias 128) = _
  rw [hs, Nat.cast_sub (hsl t ht), slotBias_succ 127]
  unfold signedSlot
  rw [slotBias_succ 24]
  push_cast
  ring

end NavierStokes.Nonuniqueness.EvenResidual
