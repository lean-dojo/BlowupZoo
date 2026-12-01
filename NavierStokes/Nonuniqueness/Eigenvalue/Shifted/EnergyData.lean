/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyDataFast
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.TableFamily

/-!
# The energy data rows of a family of stored odd fields

For a `Shifted.TableFamily 𝒟`, the data rows of the energy kernel: `dataInt 𝒟 a src l m` is `2^37`
times the coefficient `srcCoeff` of the source `src` (radial, doubled polar stencil, swirl) of the
field `a` (`dataInt_eq`), and `dataFast 𝒟 src m` packs them, the 25 fields side by side in slots of
128 bits (`signedSlot_dataFast`), computed from the stored numerator rows with a few packed
operations per field (the primitives of `NavierStokes.Nonuniqueness.Determinant.EnergyDataFast`).
`dataGuard` bounds all entries of a row by `2^44` (`natAbs_signedSlot_le_of_dataGuard`).

Rows `T` hold the data of the family (`IsDataTable 𝒟 T`) when they are the fast rows, which pass
the bound check, on the rows of the three sources and the zero row elsewhere;
`isDataTable_dataTable` assembles such rows from the lookups of the three sources, checked in
ranges (`dataRow_of_part`). They fit their slots (`IsDataTable.lt`,
`IsDataTable.natAbs_signedSlot_le`) and encode the fields of the family in an energy kernel
(`IsDataTable.dataSpec`).
-/

@[expose] public section

set_option exponentiation.threshold 20000

namespace NavierStokes.Nonuniqueness.Shifted

open FiniteRank CAS.Numerics Finset
open Determinant

set_option linter.missingDocs true

variable (𝒟 : TableFamily)

/-- The radial numerator of field `a` at `(m, l)` at the precision `2^37`, zero outside. -/
def radialAt (a l m : ℕ) : ℤ :=
  if h : a < 25 ∧ m < 300 ∧ l < 150 then
    (𝒟.tables ⟨a, h.1⟩).radialNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩ *
      2 ^ (37 - (𝒟.tables ⟨a, h.1⟩).radialPrecision)
  else 0

/-- The swirl numerator of field `a` at `(m, l)` at the precision `2^37`, zero outside. -/
def swirlAt (a l m : ℕ) : ℤ :=
  if h : a < 25 ∧ m < 300 ∧ l < 150 then
    (𝒟.tables ⟨a, h.1⟩).swirlNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩ *
      2 ^ (37 - (𝒟.tables ⟨a, h.1⟩).swirlPrecision)
  else 0

/-- The data entry of source `src`, field `a`, angular index `l`, radial index `m`. -/
def dataInt (a src l m : ℕ) : ℤ :=
  match src with
  | 0 => cFormInt l (radialAt 𝒟 a l) m
  | 1 => cFormInt l (stencilInt l (radialAt 𝒟 a l)) m
  | _ => cFormInt 1 (swirlAt 𝒟 a l) m

private theorem radialAt_eq {a : ℕ} (ha : a < 25) (l : Fin 150) (m : ℕ) :
    (radialAt 𝒟 a l m : ℝ) = 2 ^ 37 * extCol (fun k ↦ (𝒟.fieldN a).radial k l) m := by
  unfold radialAt extCol
  have hp := (𝒟.precision_le ⟨a, ha⟩).1
  by_cases hm : m < 300
  · have hfin : (⟨a % 25, Nat.mod_lt _ (by norm_num)⟩ : Fin 25) = ⟨a, ha⟩ :=
      Fin.ext (Nat.mod_eq_of_lt ha)
    rw [dite_eq_left (show a < 25 ∧ m < 300 ∧ (l : ℕ) < 150 from ⟨ha, hm, l.isLt⟩),
      dite_eq_left hm, TableFamily.fieldN, hfin]
    beta_reduce
    rw [TableFamily.field_radial]
    push_cast
    rw [show (2 : ℝ) ^ 37 = 2 ^ (37 - (𝒟.tables ⟨a, ha⟩).radialPrecision) *
      2 ^ (𝒟.tables ⟨a, ha⟩).radialPrecision by rw [← pow_add, Nat.sub_add_cancel hp]]
    field_simp
  · rw [dite_eq_right fun h ↦ hm h.2.1, dite_eq_right hm, mul_zero, Int.cast_zero]

private theorem swirlAt_eq {a : ℕ} (ha : a < 25) (l : Fin 150) (m : ℕ) :
    (swirlAt 𝒟 a l m : ℝ) = 2 ^ 37 * extCol (fun k ↦ (𝒟.fieldN a).swirl k l) m := by
  unfold swirlAt extCol
  have hp := (𝒟.precision_le ⟨a, ha⟩).2
  by_cases hm : m < 300
  · have hfin : (⟨a % 25, Nat.mod_lt _ (by norm_num)⟩ : Fin 25) = ⟨a, ha⟩ :=
      Fin.ext (Nat.mod_eq_of_lt ha)
    rw [dite_eq_left (show a < 25 ∧ m < 300 ∧ (l : ℕ) < 150 from ⟨ha, hm, l.isLt⟩),
      dite_eq_left hm, TableFamily.fieldN, hfin]
    beta_reduce
    rw [TableFamily.field_swirl]
    push_cast
    rw [show (2 : ℝ) ^ 37 = 2 ^ (37 - (𝒟.tables ⟨a, ha⟩).swirlPrecision) *
      2 ^ (𝒟.tables ⟨a, ha⟩).swirlPrecision by rw [← pow_add, Nat.sub_add_cancel hp]]
    field_simp
  · rw [dite_eq_right fun h ↦ hm h.2.1, dite_eq_right hm, mul_zero, Int.cast_zero]

/-- **The data entries.** `dataInt a src l m` is `2^37` times the coefficient of the source
`src` of the stored field `a`. -/
theorem dataInt_eq {a : ℕ} (ha : a < 25) {src : ℕ} (hs : src < 3) (l : Fin 150) (m : ℕ) :
    (dataInt 𝒟 a src l m : ℝ) = 2 ^ 37 * srcCoeff (𝒟.fieldN a) src l m := by
  have hr := radialAt_eq 𝒟 ha l
  interval_cases src
  · exact cFormInt_eq l _ _ hr m
  · exact cFormInt_eq l _ _ (stencilInt_eq l _ _ hr) m
  · exact cFormInt_eq 1 _ _ (swirlAt_eq 𝒟 ha l) m

/-- The radial row `m` of field `a`, the row of zeros past `300`. -/
def rowR (a m : ℕ) : ℕ :=
  if m < 300 then (𝒟.tablesN a).radial.getNat m % 2 ^ (40 * 150) else zeroRow40

/-- The swirl row `m` of field `a`, the row of zeros past `300`. -/
def rowS (a m : ℕ) : ℕ :=
  if m < 300 then (𝒟.tablesN a).swirl.getNat m % 2 ^ (40 * 150) else zeroRow40

/-- The precision shift of the radial array of field `a`. -/
def shR (a : ℕ) : ℕ := 37 - (𝒟.tablesN a).radialPrecision

/-- The precision shift of the swirl array of field `a`. -/
def shS (a : ℕ) : ℕ := 37 - (𝒟.tablesN a).swirlPrecision

/-- Each radial source row fits exactly 150 slots of width 40, including the biased zero row used
beyond radial index 299. -/
theorem rowR_lt (a m : ℕ) : rowR 𝒟 a m < 2 ^ (40 * 150) := by
  unfold rowR zeroRow40
  split_ifs
  · exact Nat.mod_lt _ (by positivity)
  · exact packSlots_lt fun _ _ ↦ by norm_num

/-- Each swirl source row fits exactly 150 slots of width 40, including the biased zero extension
beyond radial index 299. -/
theorem rowS_lt (a m : ℕ) : rowS 𝒟 a m < 2 ^ (40 * 150) := by
  unfold rowS zeroRow40
  split_ifs
  · exact Nat.mod_lt _ (by positivity)
  · exact packSlots_lt fun _ _ ↦ by norm_num

/-- The radial row slots: the numerators at `2^37` plus `2^(39 + s)`. -/
theorem slot_rowR {a : ℕ} (ha : a < 25) {l : ℕ} (hl : l < 150) (m : ℕ) :
    ((slot 40 l (rowR 𝒟 a m) * 2 ^ shR 𝒟 a : ℕ) : ℤ) = radialAt 𝒟 a l m + 2 ^ (39 + shR 𝒟 a) := by
  have hT := 𝒟.tablesN_eq ha
  unfold rowR radialAt shR
  rw [hT]
  by_cases hm : m < 300
  · rw [ite_eq_left hm, dite_eq_left (show a < 25 ∧ m < 300 ∧ l < 150 from ⟨ha, hm, hl⟩),
      slot_mod_two_pow (w := 40) (m := 150) hl]
    have hg := Binary64WordTree.getNat_eq_get (𝒟.tables ⟨a, ha⟩).radial ⟨m, hm⟩
    simp only at hg
    rw [hg, StoredTables.radialNumerator, signedSlot, slotBias_succ 39, pow_add]
    push_cast
    ring
  · rw [ite_eq_right hm, dite_eq_right fun h ↦ hm h.2.1, zeroRow40,
      slot_packed_eq (fun _ _ ↦ by norm_num : ∀ k < 150, (fun _ ↦ 2 ^ 39) k < 2 ^ 40),
      ite_eq_left hl, pow_add]
    push_cast
    ring

/-- The swirl row slots: the numerators at `2^37` plus `2^(39 + s)`. -/
theorem slot_rowS {a : ℕ} (ha : a < 25) {l : ℕ} (hl : l < 150) (m : ℕ) :
    ((slot 40 l (rowS 𝒟 a m) * 2 ^ shS 𝒟 a : ℕ) : ℤ) = swirlAt 𝒟 a l m + 2 ^ (39 + shS 𝒟 a) := by
  have hT := 𝒟.tablesN_eq ha
  unfold rowS swirlAt shS
  rw [hT]
  by_cases hm : m < 300
  · rw [ite_eq_left hm, dite_eq_left (show a < 25 ∧ m < 300 ∧ l < 150 from ⟨ha, hm, hl⟩),
      slot_mod_two_pow (w := 40) (m := 150) hl]
    have hg := Binary64WordTree.getNat_eq_get (𝒟.tables ⟨a, ha⟩).swirl ⟨m, hm⟩
    simp only at hg
    rw [hg, StoredTables.swirlNumerator, signedSlot, slotBias_succ 39, pow_add]
    push_cast
    ring
  · rw [ite_eq_right hm, dite_eq_right fun h ↦ hm h.2.1, zeroRow40,
      slot_packed_eq (fun _ _ ↦ by norm_num : ∀ k < 150, (fun _ ↦ 2 ^ 39) k < 2 ^ 40),
      ite_eq_left hl, pow_add]
    push_cast
    ring

/-- After conversion to 37 fractional bits, every radial numerator has magnitude at most `2^41`,
including the zero extension outside the 25 by 150 by 300 array. -/
theorem abs_radialAt_le (a l m : ℕ) : |radialAt 𝒟 a l m| ≤ 2 ^ 41 := by
  unfold radialAt
  split_ifs with h
  · have hn := 𝒟.natAbs_radialNumerator_le ⟨a, h.1⟩ ⟨m, h.2.1⟩ ⟨l, h.2.2⟩
    have hp := (𝒟.precision_ge ⟨a, h.1⟩).1
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (37 - _))]
    have h1 : |(𝒟.tables ⟨a, h.1⟩).radialNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩| ≤ 2 ^ 38 := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hn
    have h2 : (2 : ℤ) ^ (37 - (𝒟.tables ⟨a, h.1⟩).radialPrecision) ≤ 2 ^ 3 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2 : ℤ) ^ 38 * 2 ^ 3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 ^ 41 := by norm_num
  · simp

/-- After conversion to 37 fractional bits, every swirl numerator has magnitude at most `2^39`,
including all out-of-array indices. -/
theorem abs_swirlAt_le (a l m : ℕ) : |swirlAt 𝒟 a l m| ≤ 2 ^ 39 := by
  unfold swirlAt
  split_ifs with h
  · have hn := 𝒟.natAbs_swirlNumerator_le ⟨a, h.1⟩ ⟨m, h.2.1⟩ ⟨l, h.2.2⟩
    have hp := (𝒟.precision_ge ⟨a, h.1⟩).2
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (37 - _))]
    have h1 : |(𝒟.tables ⟨a, h.1⟩).swirlNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩| ≤ 2 ^ 34 := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hn
    have h2 : (2 : ℤ) ^ (37 - (𝒟.tables ⟨a, h.1⟩).swirlPrecision) ≤ 2 ^ 5 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2 : ℤ) ^ 34 * 2 ^ 5 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 ^ 39 := by norm_num
  · simp

/-- For a valid family field, converting its radial precision to 37 fractional bits requires a left
shift of at most three bits. -/
theorem shR_le {a : ℕ} (ha : a < 25) : shR 𝒟 a ≤ 3 := by
  have := (𝒟.precision_ge ⟨a, ha⟩).1
  unfold shR; rw [𝒟.tablesN_eq ha]; omega

/-- For a valid family field, converting its swirl precision to 37 fractional bits requires a left
shift of at most five bits. -/
theorem shS_le {a : ℕ} (ha : a < 25) : shS 𝒟 a ≤ 5 := by
  have := (𝒟.precision_ge ⟨a, ha⟩).2
  unfold shS; rw [𝒟.tablesN_eq ha]; omega

/-- The radial row before `m`, the row of zeros at `m = 0`. -/
def predRowR (a m : ℕ) : ℕ := if 0 < m then rowR 𝒟 a (m - 1) else zeroRow40

/-- The swirl row before `m`, the row of zeros at `m = 0`. -/
def predRowS (a m : ℕ) : ℕ := if 0 < m then rowS 𝒟 a (m - 1) else zeroRow40

/-- The predecessor radial row fits the same 150 width-40 slots, with a biased zero row at index
zero rather than a repeated first row. -/
theorem predRowR_lt (a m : ℕ) : predRowR 𝒟 a m < 2 ^ (40 * 150) := by
  unfold predRowR; split_ifs; exacts [rowR_lt 𝒟 _ _, zeroRow40_lt]

/-- The predecessor swirl row fits the same 150 width-40 slots, with a biased zero row at index
zero. -/
theorem predRowS_lt (a m : ℕ) : predRowS 𝒟 a m < 2 ^ (40 * 150) := by
  unfold predRowS; split_ifs; exacts [rowS_lt 𝒟 _ _, zeroRow40_lt]

/-- A valid angular slot of the predecessor radial row recovers the previous 37-bit numerator plus
its shifted bias; at radial index zero the numerator is zero. -/
theorem slot_predRowR {a : ℕ} (ha : a < 25) {l : ℕ} (hl : l < 150) (m : ℕ) :
    ((slot 40 l (predRowR 𝒟 a m) * 2 ^ shR 𝒟 a : ℕ) : ℤ) =
      (if 0 < m then radialAt 𝒟 a l (m - 1) else 0) + 2 ^ (39 + shR 𝒟 a) := by
  unfold predRowR
  split_ifs
  · exact slot_rowR 𝒟 ha hl _
  · rw [slot_zeroRow40 hl, pow_add]; push_cast; ring

/-- A valid angular slot of the predecessor swirl row recovers the previous 37-bit numerator plus
its shifted bias, with zero numerator at the first radial index. -/
theorem slot_predRowS {a : ℕ} (ha : a < 25) {l : ℕ} (hl : l < 150) (m : ℕ) :
    ((slot 40 l (predRowS 𝒟 a m) * 2 ^ shS 𝒟 a : ℕ) : ℤ) =
      (if 0 < m then swirlAt 𝒟 a l (m - 1) else 0) + 2 ^ (39 + shS 𝒟 a) := by
  unfold predRowS
  split_ifs
  · exact slot_rowS 𝒟 ha hl _
  · rw [slot_zeroRow40 hl, pow_add]; push_cast; ring

/-- The swirl c-form of field `a` at radial index `m`, slots at `2^127`. -/
def seg2 (a m : ℕ) : ℕ :=
  Nat.sub (Nat.add (spreadRow (shS 𝒟 a) (rowS 𝒟 a m)) cc128) (spreadRow (shS 𝒟 a) (predRowS 𝒟 a m))

/-- The swirl segment packs its 150 c-form numerators with bias `2^127` in width-128 positions. The
row and predecessor biases cancel in their difference. -/
theorem seg2_cast {a : ℕ} (ha : a < 25) (m : ℕ) :
    (seg2 𝒟 a m : ℤ) = ∑ l ∈ range 150, (dataInt 𝒟 a 2 l m + 2 ^ 127) * 2 ^ (128 * l) := by
  have hs := shS_le 𝒟 ha
  have hp : spreadRow (shS 𝒟 a) (predRowS 𝒟 a m) ≤ cc128 :=
      le_cc128 (predRowS_lt 𝒟 a m) fun l hl ↦ by
    rw [slot_predRowS 𝒟 ha hl m]
    have h1 := abs_swirlAt_le 𝒟 a l (m - 1)
    have h2 : (2 : ℤ) ^ (39 + shS 𝒟 a) ≤ 2 ^ 44 := pow_le_pow_right₀ (by norm_num) (by omega)
    split_ifs <;> nlinarith [abs_le.mp h1]
  unfold seg2
  simp only [Nat.add_eq, Nat.sub_eq]
  rw [Nat.cast_sub (le_trans hp (Nat.le_add_left _ _)), Nat.cast_add,
    spreadRow_cast _ (rowS_lt 𝒟 a m), spreadRow_cast _ (predRowS_lt 𝒟 a m), cc128_cast,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l hl ↦ ?_
  have hl' := mem_range.mp hl
  rw [slot_rowS 𝒟 ha hl' m, slot_predRowS 𝒟 ha hl' m]
  simp only [dataInt, cFormInt, one_ne_zero, ↓reduceIte, swirlAt]
  split_ifs <;> ring

/-- The radial c-form of field `a` at radial index `m`, slots at `2^127`: the differences of
consecutive rows, the column `l = 0` restored through the lowest slot. -/
def seg0 (a m : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.sub (Nat.add (spreadRow (shR 𝒟 a) (rowR 𝒟 a m)) cc128)
      (spreadRow (shR 𝒟 a) (predRowR 𝒟 a m)))
    (spreadRow (shR 𝒟 a) (predRowR 𝒟 a m) % 2 ^ 128)) (2 ^ (39 + shR 𝒟 a))

/-- The radial segment packs its 150 c-form numerators with bias `2^127`. Its lowest-slot correction
restores the exceptional angular column zero after taking radial differences. -/
theorem seg0_cast {a : ℕ} (ha : a < 25) (m : ℕ) :
    (seg0 𝒟 a m : ℤ) = ∑ l ∈ range 150, (dataInt 𝒟 a 0 l m + 2 ^ 127) * 2 ^ (128 * l) := by
  have hs := shR_le 𝒟 ha
  have hbp : ∀ l < 150, ((slot 40 l (predRowR 𝒟 a m) * 2 ^ shR 𝒟 a : ℕ) : ℤ) ≤ 2 ^ 127 := by
    intro l hl
    rw [slot_predRowR 𝒟 ha hl m]
    have h1 := abs_radialAt_le 𝒟 a l (m - 1)
    have h2 : (2 : ℤ) ^ (39 + shR 𝒟 a) ≤ 2 ^ 42 := pow_le_pow_right₀ (by norm_num) (by omega)
    split_ifs <;> nlinarith [abs_le.mp h1]
  have hp : spreadRow (shR 𝒟 a) (predRowR 𝒟 a m) ≤ cc128 := le_cc128 (predRowR_lt 𝒟 a m) hbp
  have hr0 := spreadRow_mod (s := shR 𝒟 a) (by omega) (predRowR_lt 𝒟 a m)
  -- the first difference, then the lowest slot
  set D :=
      Nat.sub (Nat.add (spreadRow (shR 𝒟 a) (rowR 𝒟 a m)) cc128) (spreadRow (shR 𝒟 a) (predRowR 𝒟 a
          m))
  have hD : (D : ℤ) = ∑ l ∈ range 150, (((slot 40 l (rowR 𝒟 a m) * 2 ^ shR 𝒟 a : ℕ) : ℤ) + 2 ^ 127 -
      ((slot 40 l (predRowR 𝒟 a m) * 2 ^ shR 𝒟 a : ℕ) : ℤ)) * 2 ^ (128 * l) := by
    simp only [D, Nat.add_eq, Nat.sub_eq]
    rw [Nat.cast_sub (le_trans hp (Nat.le_add_left _ _)), Nat.cast_add,
      spreadRow_cast _ (rowR_lt 𝒟 a m), spreadRow_cast _ (predRowR_lt 𝒟 a m), cc128_cast,
      ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have hβ : 2 ^ (39 + shR 𝒟 a) ≤ Nat.add D (spreadRow (shR 𝒟 a) (predRowR 𝒟 a m) % 2 ^ 128) := by
    have h0 : ((2 ^ (39 + shR 𝒟 a) : ℕ) : ℤ) ≤ (D : ℤ) + ((slot 40 0 (predRowR 𝒟 a m) *
        2 ^ shR 𝒟 a : ℕ) : ℤ) := by
      rw [hD, show (150 : ℕ) = 149 + 1 from rfl, sum_range_succ']
      have hrest : 0 ≤ ∑ l ∈ range 149, (((slot 40 (l + 1) (rowR 𝒟 a m) * 2 ^ shR 𝒟 a : ℕ) : ℤ) +
          2 ^ 127 - ((slot 40 (l + 1) (predRowR 𝒟 a m) * 2 ^ shR 𝒟 a : ℕ) : ℤ)) *
          2 ^ (128 * (l + 1)) :=
        sum_nonneg fun l hl ↦ mul_nonneg (by
          have h1 := hbp (l + 1) (by have := mem_range.mp hl; omega)
          have h2 := Nat.cast_nonneg (α := ℤ) (slot 40 (l + 1) (rowR 𝒟 a m) * 2 ^ shR 𝒟 a)
          linarith) (by positivity)
      have hpos : (0 : ℤ) ≤ ((slot 40 0 (rowR 𝒟 a m) * 2 ^ shR 𝒟 a : ℕ) : ℤ) := by positivity
      have h2' : 2 ^ (39 + shR 𝒟 a) ≤ 2 ^ 42 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : ((2 ^ (39 + shR 𝒟 a) : ℕ) : ℤ) ≤ 2 ^ 42 := by exact_mod_cast h2'
      simp only [mul_zero, pow_zero, mul_one]
      nlinarith
    rw [Nat.add_eq, hr0]
    exact_mod_cast h0
  unfold seg0
  rw [Nat.sub_eq, Nat.cast_sub hβ, Nat.add_eq, Nat.cast_add, hr0, hD,
    show (150 : ℕ) = 149 + 1 from rfl, sum_range_succ', sum_range_succ' _ 149]
  have hrest : ∀ l ∈ range 149, (((slot 40 (l + 1) (rowR 𝒟 a m) * 2 ^ shR 𝒟 a : ℕ) : ℤ) + 2 ^ 127 -
      ((slot 40 (l + 1) (predRowR 𝒟 a m) * 2 ^ shR 𝒟 a : ℕ) : ℤ)) * 2 ^ (128 * (l + 1)) =
      (dataInt 𝒟 a 0 (l + 1) m + 2 ^ 127) * 2 ^ (128 * (l + 1)) := fun l hl ↦ by
    have hl' : l + 1 < 150 := by have := mem_range.mp hl; omega
    rw [slot_rowR 𝒟 ha hl' m, slot_predRowR 𝒟 ha hl' m]
    simp only [dataInt, cFormInt, Nat.add_one_ne_zero, ↓reduceIte]
    split_ifs <;> ring
  rw [sum_congr rfl hrest, slot_rowR 𝒟 ha (by norm_num) m, slot_predRowR 𝒟 ha (by norm_num) m]
  simp only [dataInt, cFormInt, ↓reduceIte, mul_zero, pow_zero, mul_one]
  push_cast
  ring

/-- The doubled polar stencil formed from bounded radial numerators has magnitude at most `2^51`,
including the special column-zero coefficients and the zero tail beyond index 300. -/
theorem abs_stencilInt_radialAt_le (a l k : ℕ) : |stencilInt l (radialAt 𝒟 a l) k| ≤ 2 ^ 51 := by
  unfold stencilInt
  by_cases hk : k < 301
  · rw [ite_eq_left hk]
    have h1 := abs_radialAt_le 𝒟 a l k
    have h3 := abs_radialAt_le 𝒟 a l (k + 1)
    have hk' : (k : ℤ) ≤ 300 := by exact_mod_cast Nat.lt_succ_iff.mp hk
    have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    have hc3 : |(if l = 0 then (3 : ℤ) else 4)| ≤ 4 := by split_ifs <;> norm_num
    have hd : |((k : ℤ) - 1 + if l = 0 then 1 else 2)| ≤ 302 := by
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hp : |(if 0 < k then radialAt 𝒟 a l (k - 1) else 0)| ≤ 2 ^ 41 := by
      by_cases h0 : 0 < k
      · rw [ite_eq_left h0]; exact abs_radialAt_le 𝒟 a l (k - 1)
      · rw [ite_eq_right h0]; simp
    have hA : |(if l = 0 then (3 : ℤ) else 4) * radialAt 𝒟 a l k| ≤ 4 * 2 ^ 41 := by
      rw [abs_mul]; exact mul_le_mul hc3 h1 (abs_nonneg _) (by norm_num)
    have hB : |((k : ℤ) - 1 + if l = 0 then 1 else 2) *
        (if 0 < k then radialAt 𝒟 a l (k - 1) else 0)| ≤ 302 * 2 ^ 41 := by
      rw [abs_mul]; exact mul_le_mul hd hp (abs_nonneg _) (by norm_num)
    have hC : |((k : ℤ) + 1) * radialAt 𝒟 a l (k + 1)| ≤ 301 * 2 ^ 41 := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ k + 1)]
      exact mul_le_mul (by linarith) h3 (abs_nonneg _) (by norm_num)
    calc _ ≤ |(if l = 0 then (3 : ℤ) else 4) * radialAt 𝒟 a l k +
          ((k : ℤ) - 1 + if l = 0 then 1 else 2) * (if 0 < k then radialAt 𝒟 a l (k - 1) else 0)| +
          |((k : ℤ) + 1) * radialAt 𝒟 a l (k + 1)| := abs_sub _ _
      _ ≤ 4 * 2 ^ 41 + 302 * 2 ^ 41 + 301 * 2 ^ 41 := by
          have := abs_add_le ((if l = 0 then (3 : ℤ) else 4) * radialAt 𝒟 a l k)
            (((k : ℤ) - 1 + if l = 0 then 1 else 2) * (if 0 < k then radialAt 𝒟 a l (k - 1) else 0))
          linarith
      _ ≤ 2 ^ 51 := by norm_num
  · rw [ite_eq_right hk]; simp

/-- The doubled polar stencil of field `a` at the radial index `k`, slots at `2^126`: the
combination `4 x_k + (k+1) x_{k-1} - (k+1) x_{k+1}` of the spread rows, the column `l = 0`
corrected to `3 x_k + k x_{k-1} - (k+1) x_{k+1}`. -/
def stRow (a k : ℕ) : ℕ :=
  if k < 301 then
    Nat.sub (Nat.sub (Nat.add (Nat.sub (Nat.add (Nat.add
          (Nat.mul 4 (spreadRow (shR 𝒟 a) (rowR 𝒟 a k)))
          (Nat.mul (k + 1) (spreadRow (shR 𝒟 a) (predRowR 𝒟 a k))))
          (Nat.mul (2 ^ 126 - 4 * 2 ^ (39 + shR 𝒟 a)) ones128))
        (Nat.mul (k + 1) (spreadRow (shR 𝒟 a) (rowR 𝒟 a (k + 1))))) (2 * 2 ^ (39 + shR 𝒟 a)))
      (spreadRow (shR 𝒟 a) (rowR 𝒟 a k) % 2 ^ 128)) (spreadRow (shR 𝒟 a) (predRowR 𝒟 a k) % 2 ^ 128)
  else oo128

/-- The packed polar stencil has coefficients `stencilInt` biased by `2^126`, with the exceptional
column zero corrected and the radial tail represented by biased zeros. -/
theorem stRow_cast {a : ℕ} (ha : a < 25) (k : ℕ) :
    (stRow 𝒟 a k : ℤ) =
      ∑ l ∈ range 150, (stencilInt l (radialAt 𝒟 a l) k + 2 ^ 126) * 2 ^ (128 * l) := by
  unfold stRow
  by_cases hk : k < 301
  swap
  · rw [ite_eq_right hk, oo128, packSlots_eq_sum]
    push_cast
    refine sum_congr rfl fun l _ ↦ ?_
    rw [stencilInt, ite_eq_right hk]; ring
  rw [ite_eq_left hk]
  have hs := shR_le 𝒟 ha
  set s := shR 𝒟 a
  have hc4 : (((2 ^ 126 - 4 * 2 ^ (39 + s) : ℕ)) : ℤ) = 2 ^ 126 - 4 * 2 ^ (39 + s) := by
    have : 4 * 2 ^ (39 + s) ≤ 2 ^ 126 := by
      calc 4 * 2 ^ (39 + s) ≤ 4 * 2 ^ 42 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
            (by norm_num) (by omega))
        _ ≤ 2 ^ 126 := by norm_num
    rw [Nat.cast_sub this]; push_cast; ring
  set β : ℤ := 2 ^ (39 + s)
  have hβ : β ≤ 2 ^ 42 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hβ0 : 0 < β := by positivity
  set Y := spreadRow s (rowR 𝒟 a k)
  set Yp := spreadRow s (predRowR 𝒟 a k)
  set Yn := spreadRow s (rowR 𝒟 a (k + 1))
  set y : ℕ → ℤ := fun l ↦ ((slot 40 l (rowR 𝒟 a k) * 2 ^ s : ℕ) : ℤ)
  set yp : ℕ → ℤ := fun l ↦ ((slot 40 l (predRowR 𝒟 a k) * 2 ^ s : ℕ) : ℤ)
  set yn : ℕ → ℤ := fun l ↦ ((slot 40 l (rowR 𝒟 a (k + 1)) * 2 ^ s : ℕ) : ℤ)
  have hY : (Y : ℤ) = ∑ l ∈ range 150, y l * 2 ^ (128 * l) := spreadRow_cast s (rowR_lt 𝒟 a k)
  have hYp : (Yp : ℤ) = ∑ l ∈ range 150, yp l * 2 ^ (128 * l) :=
      spreadRow_cast s (predRowR_lt 𝒟 a k)
  have hYn : (Yn : ℤ) = ∑ l ∈ range 150, yn l * 2 ^ (128 * l) :=
    spreadRow_cast s (rowR_lt 𝒟 a (k + 1))
  have hy : ∀ l < 150, y l = radialAt 𝒟 a l k + β := fun l hl ↦ slot_rowR 𝒟 ha hl k
  have hyp : ∀ l < 150, yp l = (if 0 < k then radialAt 𝒟 a l (k - 1) else 0) + β :=
    fun l hl ↦ slot_predRowR 𝒟 ha hl k
  have hyn : ∀ l < 150, yn l = radialAt 𝒟 a l (k + 1) + β := fun l hl ↦ slot_rowR 𝒟 ha hl (k + 1)
  have hb : ∀ l, |radialAt 𝒟 a l k| ≤ 2 ^ 41 ∧ |radialAt 𝒟 a l (k + 1)| ≤ 2 ^ 41 ∧
      |(if 0 < k then radialAt 𝒟 a l (k - 1) else 0)| ≤ 2 ^ 41 := fun l ↦
    ⟨abs_radialAt_le 𝒟 a l k, abs_radialAt_le 𝒟 a l (k + 1), by
      by_cases h0 : 0 < k
      · rw [ite_eq_left h0]; exact abs_radialAt_le 𝒟 a l (k - 1)
      · rw [ite_eq_right h0]; simp⟩
  have hk1 : ((k + 1 : ℕ) : ℤ) ≤ 301 := by exact_mod_cast hk
  -- the first combination
  set A := Nat.add (Nat.add (Nat.mul 4 Y) (Nat.mul (k + 1) Yp))
    (Nat.mul (2 ^ 126 - 4 * 2 ^ (39 + s)) ones128)
  have hA : (A : ℤ) = ∑ l ∈ range 150, (4 * y l + (k + 1 : ℕ) * yp l + (2 ^ 126 - 4 * β)) *
      2 ^ (128 * l) := by
    simp only [A, Nat.add_eq, Nat.mul_eq]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hc4, hY, hYp,
      ones128_cast]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    push_cast; ring
  have hle1 : Nat.mul (k + 1) Yn ≤ A := by
    have : ((Nat.mul (k + 1) Yn : ℕ) : ℤ) ≤ A := by
      rw [hA, Nat.mul_eq, Nat.cast_mul, hYn, mul_sum]
      refine sum_le_sum fun l hl ↦ ?_
      have hl' := mem_range.mp hl
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hy l hl', hyp l hl', hyn l hl']
      obtain ⟨h1, h2, h3⟩ := hb l
      have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
      nlinarith
    exact_mod_cast this
  set B := Nat.sub A (Nat.mul (k + 1) Yn)
  have hB : (B : ℤ) = ∑ l ∈ range 150, (4 * y l + (k + 1 : ℕ) * yp l + (2 ^ 126 - 4 * β) -
      (k + 1 : ℕ) * yn l) * 2 ^ (128 * l) := by
    simp only [B, Nat.sub_eq]
    rw [Nat.cast_sub hle1, hA, Nat.mul_eq, Nat.cast_mul, hYn, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ ↦ ?_; ring
  have hbl : ∀ l < 150, 4 * y l + (k + 1 : ℕ) * yp l + (2 ^ 126 - 4 * β) - (k + 1 : ℕ) * yn l =
      stencilInt l (radialAt 𝒟 a l) k + 2 ^ 126 + (if l = 0 then radialAt 𝒟 a l k +
        (if 0 < k then radialAt 𝒟 a l (k - 1) else 0) else 0) := by
    intro l hl
    rw [hy l hl, hyp l hl, hyn l hl, stencilInt, ite_eq_left hk]
    push_cast
    split_ifs <;> ring
  have hm0 := spreadRow_mod (s := s) (by omega) (rowR_lt 𝒟 a k)
  have hm1 := spreadRow_mod (s := s) (by omega) (predRowR_lt 𝒟 a k)
  have hB0 : (B : ℤ) ≥ 2 ^ 126 - 2 ^ 53 := by
    rw [hB, show (150 : ℕ) = 149 + 1 from rfl, sum_range_succ']
    have hrest : 0 ≤ ∑ l ∈ range 149, (4 * y (l + 1) + (k + 1 : ℕ) * yp (l + 1) +
        (2 ^ 126 - 4 * β) - (k + 1 : ℕ) * yn (l + 1)) * 2 ^ (128 * (l + 1)) :=
      sum_nonneg fun l hl ↦ mul_nonneg (by
        have hl' : l + 1 < 150 := by have := mem_range.mp hl; omega
        rw [hbl _ hl']
        have := abs_le.mp (abs_stencilInt_radialAt_le 𝒟 a (l + 1) k)
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        linarith) (by positivity)
    rw [hbl 0 (by norm_num)]
    have h1 := abs_le.mp (abs_stencilInt_radialAt_le 𝒟 a 0 k)
    obtain ⟨h2, -, h3⟩ := hb 0
    have := abs_le.mp h2; have := abs_le.mp h3
    simp only [↓reduceIte, mul_zero, pow_zero, mul_one]
    linarith
  have hy0 : y 0 ≤ 2 ^ 43 := by rw [hy 0 (by norm_num)]; have := abs_le.mp (hb 0).1; linarith
  have hyp0 : yp 0 ≤ 2 ^ 43 := by rw [hyp 0 (by norm_num)]; have := abs_le.mp (hb 0).2.2; linarith
  have hle2 : Y % 2 ^ 128 ≤ Nat.add B (2 * 2 ^ (39 + s)) := by
    have : ((Y % 2 ^ 128 : ℕ) : ℤ) ≤ ((Nat.add B (2 * 2 ^ (39 + s)) : ℕ) : ℤ) := by
      rw [hm0, Nat.add_eq]; push_cast; change y 0 ≤ _; linarith
    exact_mod_cast this
  have hle3 : Yp % 2 ^ 128 ≤ Nat.sub (Nat.add B (2 * 2 ^ (39 + s))) (Y % 2 ^ 128) := by
    have : ((Yp % 2 ^ 128 : ℕ) : ℤ) ≤
        ((Nat.sub (Nat.add B (2 * 2 ^ (39 + s))) (Y % 2 ^ 128) : ℕ) : ℤ) := by
      rw [Nat.sub_eq, Nat.cast_sub hle2, hm0, hm1, Nat.add_eq]; push_cast
      change yp 0 ≤ _ - y 0; linarith
    exact_mod_cast this
  change ((Nat.sub (Nat.sub (Nat.add B (2 * 2 ^ (39 + s))) (Y % 2 ^ 128)) (Yp % 2 ^ 128) : ℕ) :
    ℤ) = _
  rw [Nat.sub_eq, Nat.cast_sub hle3, Nat.sub_eq, Nat.cast_sub hle2, Nat.add_eq, Nat.cast_add,
    hm0, hm1, hB, show (150 : ℕ) = 149 + 1 from rfl, sum_range_succ', sum_range_succ' _ 149]
  have hrest : ∀ l ∈ range 149, (4 * y (l + 1) + (k + 1 : ℕ) * yp (l + 1) + (2 ^ 126 - 4 * β) -
      (k + 1 : ℕ) * yn (l + 1)) * 2 ^ (128 * (l + 1)) =
      (stencilInt (l + 1) (radialAt 𝒟 a (l + 1)) k + 2 ^ 126) * 2 ^ (128 * (l + 1)) := fun l hl ↦ by
    rw [hbl _ (by have := mem_range.mp hl; omega)]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, add_zero]
  rw [sum_congr rfl hrest, hbl 0 (by norm_num), slot_rowR 𝒟 ha (show 0 < 150 by norm_num) k,
    slot_predRowR 𝒟 ha (show 0 < 150 by norm_num) k]
  simp only [↓reduceIte, mul_zero, pow_zero, mul_one]
  push_cast
  ring

/-- The stencil row before `m`, zero at `m = 0`. -/
def predStRow (a m : ℕ) : ℕ := if 0 < m then stRow 𝒟 a (m - 1) else oo128

/-- The c-form of the doubled polar stencil of field `a` at radial index `m`, slots at
`2^127`. -/
def seg1 (a m : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.sub (Nat.add (stRow 𝒟 a m) cc128) (predStRow 𝒟 a m))
    (predStRow 𝒟 a m % 2 ^ 128)) (2 ^ 126)

/-- The predecessor stencil row packs the previous stencil coefficients with bias `2^126`; its
entire numerator row is zero at radial index zero. -/
theorem predStRow_cast {a : ℕ} (ha : a < 25) (m : ℕ) :
    (predStRow 𝒟 a m : ℤ) = ∑ l ∈ range 150, ((if 0 < m then stencilInt l (radialAt 𝒟 a l) (m - 1)
      else 0) + 2 ^ 126) * 2 ^ (128 * l) := by
  unfold predStRow
  split_ifs
  · exact stRow_cast 𝒟 ha _
  · rw [oo128, packSlots_eq_sum]; push_cast; simp

/-- The polar segment packs the c-form of the doubled stencil with bias `2^127`. The predecessor and
lowest-column corrections match the scalar c-form at every radial index. -/
theorem seg1_cast {a : ℕ} (ha : a < 25) (m : ℕ) :
    (seg1 𝒟 a m : ℤ) = ∑ l ∈ range 150, (dataInt 𝒟 a 1 l m + 2 ^ 127) * 2 ^ (128 * l) := by
  set tp : ℕ → ℤ := fun l ↦ (if 0 < m then stencilInt l (radialAt 𝒟 a l) (m - 1) else 0) + 2 ^ 126
  set t : ℕ → ℤ := fun l ↦ stencilInt l (radialAt 𝒟 a l) m + 2 ^ 126
  have htp : ∀ l, |tp l - 2 ^ 126| ≤ 2 ^ 51 := fun l ↦ by
    simp only [tp, add_sub_cancel_right]
    split_ifs
    · exact abs_stencilInt_radialAt_le 𝒟 a l (m - 1)
    · simp
  have ht : ∀ l, |t l - 2 ^ 126| ≤ 2 ^ 51 := fun l ↦ by
    simp only [t, add_sub_cancel_right]; exact abs_stencilInt_radialAt_le 𝒟 a l m
  have hP := predStRow_cast 𝒟 ha m
  have hS := stRow_cast 𝒟 ha m
  have hle1 : predStRow 𝒟 a m ≤ Nat.add (stRow 𝒟 a m) cc128 := by
    have : (predStRow 𝒟 a m : ℤ) ≤ ((Nat.add (stRow 𝒟 a m) cc128 : ℕ) : ℤ) := by
      rw [Nat.add_eq, Nat.cast_add, hP, hS, cc128_cast, ← sum_add_distrib]
      refine sum_le_sum fun l _ ↦ ?_
      have h1 := abs_le.mp (htp l); have h2 := abs_le.mp (ht l)
      have h3 : tp l ≤ t l + 2 ^ 127 := by linarith
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (by norm_num) _)
    exact_mod_cast this
  have hmod : ((predStRow 𝒟 a m % 2 ^ 128 : ℕ) : ℤ) = tp 0 :=
    mod_of_cast_eq (fun l _ ↦ by have := abs_le.mp (htp l); constructor <;> linarith) hP
  set D := Nat.sub (Nat.add (stRow 𝒟 a m) cc128) (predStRow 𝒟 a m)
  have hD : (D : ℤ) = ∑ l ∈ range 150, (t l + 2 ^ 127 - tp l) * 2 ^ (128 * l) := by
    simp only [D, Nat.sub_eq]
    rw [Nat.cast_sub hle1, Nat.add_eq, Nat.cast_add, hP, hS, cc128_cast, ← sum_add_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have hle2 : 2 ^ 126 ≤ Nat.add D (predStRow 𝒟 a m % 2 ^ 128) := by
    have : ((2 ^ 126 : ℕ) : ℤ) ≤ ((Nat.add D (predStRow 𝒟 a m % 2 ^ 128) : ℕ) : ℤ) := by
      rw [Nat.add_eq, Nat.cast_add, hmod, hD, show (150 : ℕ) = 149 + 1 from rfl, sum_range_succ']
      have hrest : 0 ≤ ∑ l ∈ range 149, (t (l + 1) + 2 ^ 127 - tp (l + 1)) * 2 ^ (128 * (l + 1)) :=
        sum_nonneg fun l _ ↦ mul_nonneg (by
          have h1 := abs_le.mp (htp (l + 1)); have h2 := abs_le.mp (ht (l + 1)); linarith)
          (by positivity)
      have h2 := abs_le.mp (ht 0)
      simp only [mul_zero, pow_zero, mul_one]
      rw [Nat.cast_pow, Nat.cast_ofNat]
      linarith
    exact_mod_cast this
  unfold seg1
  rw [Nat.sub_eq, Nat.cast_sub hle2, Nat.add_eq, Nat.cast_add, hmod, hD,
    show (150 : ℕ) = 149 + 1 from rfl, sum_range_succ', sum_range_succ' _ 149]
  have hrest : ∀ l ∈ range 149, (t (l + 1) + 2 ^ 127 - tp (l + 1)) * 2 ^ (128 * (l + 1)) =
      (dataInt 𝒟 a 1 (l + 1) m + 2 ^ 127) * 2 ^ (128 * (l + 1)) := fun l _ ↦ by
    simp only [t, tp, dataInt, cFormInt, Nat.add_one_ne_zero, ↓reduceIte]
    split_ifs <;> ring
  rw [sum_congr rfl hrest]
  simp only [t, tp, dataInt, cFormInt, ↓reduceIte, mul_zero, pow_zero, mul_one]
  push_cast
  ring

/-- The segment of source `src` of field `a` at radial index `m`. -/
def segOf (src a m : ℕ) : ℕ :=
  if src = 0 then seg0 𝒟 a m else if src = 1 then seg1 𝒟 a m else seg2 𝒟 a m

/-- The packed data row of source `src` at radial index `m`, by packed operations. -/
def dataFast (src m : ℕ) : ℕ := packSlots (128 * 150) 25 fun a ↦ segOf 𝒟 src a m

/-- All three scalar source numerators have the preliminary bound `2^52`, including the swirl
fallback for source indices above two. This supplies signed-slot fit before the sharper row
guard. -/
theorem abs_dataInt_le {a : ℕ} (src l m : ℕ) : |dataInt 𝒟 a src l m| ≤ 2 ^ 52 := by
  have hc : ∀ (l : ℕ) (x : ℕ → ℤ) (B : ℤ), (∀ k, |x k| ≤ B) → |cFormInt l x m| ≤ 2 * B :=
    fun l x B hx ↦ by
      have hB := (abs_nonneg _).trans (hx 0)
      unfold cFormInt
      split_ifs
      · linarith [hx m]
      · have := abs_sub (x m) (x (m - 1)); linarith [hx m, hx (m - 1)]
      · simp only [sub_zero]; linarith [hx m]
  have h41 : (2 : ℤ) * 2 ^ 41 ≤ 2 ^ 52 := by norm_num
  have h51 : (2 : ℤ) * 2 ^ 51 ≤ 2 ^ 52 := by norm_num
  have h39 : (2 : ℤ) * 2 ^ 39 ≤ 2 ^ 52 := by norm_num
  rcases src with _ | _ | src
  · exact (hc l _ _ (abs_radialAt_le 𝒟 a l)).trans h41
  · exact (hc l _ _ (abs_stencilInt_radialAt_le 𝒟 a l)).trans h51
  · simp only [dataInt]
    exact (hc 1 _ _ (abs_swirlAt_le 𝒟 a l)).trans h39

/-- For a valid source and field, selecting its segment gives the width-128 polynomial packing of
150 source numerators biased by `2^127`. -/
theorem segOf_cast {src : ℕ} (hs : src < 3) {a : ℕ} (ha : a < 25) (m : ℕ) :
    (segOf 𝒟 src a m : ℤ) = ∑ l ∈ range 150, (dataInt 𝒟 a src l m + 2 ^ 127) * 2 ^ (128 * l) := by
  unfold segOf
  by_cases h0 : src = 0
  · subst h0; rw [ite_eq_left rfl]; exact seg0_cast 𝒟 ha m
  by_cases h1 : src = 1
  · subst h1; rw [ite_eq_right h0, ite_eq_left rfl]; exact seg1_cast 𝒟 ha m
  have h2 : src = 2 := by omega
  subst h2; rw [ite_eq_right h0, ite_eq_right h1]; exact seg2_cast 𝒟 ha m

private theorem fits_dataInt (a src l m : ℕ) : FitsSlot 128 (dataInt 𝒟 a src l m) :=
  fitsSlot_of_natAbs_le (m := 2 ^ 52) (by
    have := abs_dataInt_le 𝒟 (a := a) src l m
    rw [Int.abs_eq_natAbs] at this; exact_mod_cast this) (by norm_num)

/-- For a valid source and field, the natural segment is exactly the biased packing of its 150
source numerators; their preliminary bounds justify natural conversion without loss. -/
theorem segOf_eq {src : ℕ} (hs : src < 3) {a : ℕ} (ha : a < 25) (m : ℕ) :
    segOf 𝒟 src a m = biasedPack 128 150 fun l ↦ dataInt 𝒟 a src l m := by
  have : (segOf 𝒟 src a m : ℤ) = (biasedPack 128 150 fun l ↦ dataInt 𝒟 a src l m : ℕ) := by
    rw [segOf_cast 𝒟 hs ha m, biasedPack, packSlots_eq_sum, Nat.cast_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Nat.cast_mul, encodeSlot_of_fits (fits_dataInt 𝒟 a src l m), slotBias_succ 127]
    push_cast; ring
  exact_mod_cast this

/-- **The fast data rows.** Every signed slot of `dataFast src m` is a data entry. -/
theorem signedSlot_dataFast {src : ℕ} (hs : src < 3) {a l : ℕ} (ha : a < 25) (hl : l < 150)
    (m : ℕ) : signedSlot 128 (150 * a + l) (dataFast 𝒟 src m) = dataInt 𝒟 a src l m := by
  rw [signedSlot, ← slot_slot_mul hl, dataFast,
    slot_packed_eq (f := fun a ↦ segOf 𝒟 src a m) (fun a' ha' ↦ by
      rw [segOf_eq 𝒟 hs (by omega)]; exact biasedPack_lt _ _ _),
    ite_eq_left ha, ← signedSlot, segOf_eq 𝒟 hs ha]
  exact signedSlot_biasedPack (f := fun l ↦ dataInt 𝒟 a src l m) hl (fits_dataInt 𝒟 _ _ _ _)

/-- For any radial index and valid source, the fast row fits all 25 fields side by side in 3,750
width-128 slots. -/
theorem dataFast_lt {src : ℕ} (hs : src < 3) (m : ℕ) :
    dataFast 𝒟 src m < 2 ^ (128 * (25 * 150)) := by
  rw [show 128 * (25 * 150) = 128 * 150 * 25 by norm_num]
  exact packSlots_lt fun a ha ↦ by rw [segOf_eq 𝒟 hs ha]; exact biasedPack_lt _ _ _

/-- A passing bound check bounds every signed slot of a fast data row by `2^44`. -/
theorem natAbs_signedSlot_le_of_dataGuard {src m : ℕ} (hs : src < 3)
    (h : dataGuard (dataFast 𝒟 src m) = true) {k : ℕ} (hk : k < 25 * 150) :
    (signedSlot 128 k (dataFast 𝒟 src m)).natAbs ≤ 2 ^ 44 := by
  set x := dataFast 𝒟 src m
  have hsig : ∀ k < 25 * 150, signedSlot 128 k x = dataInt 𝒟 (k / 150) src (k % 150) m := by
    intro k hk
    have := signedSlot_dataFast 𝒟 hs (a := k / 150) (l := k % 150) (by omega)
      (Nat.mod_lt _ (by norm_num)) m
    rw [Nat.div_add_mod k 150] at this
    exact this
  rw [hsig k hk]
  have hlt : x < 2 ^ (128 * (25 * 150)) := dataFast_lt 𝒟 hs m
  have hpack := packSlots_slot hlt
  have hslot : ∀ k < 25 * 150, (slot 128 k x : ℤ) = dataInt 𝒟 (k / 150) src (k % 150) m + 2 ^ 127 :=
    fun k hk ↦ by
      have := hsig k hk
      rw [signedSlot, slotBias_succ 127] at this
      push_cast at this
      linarith
  have hb : ∀ k < 25 * 150, slot 128 k x + 2 ^ 44 < 2 ^ 128 := by
    intro k hk
    have h1 := hslot k hk
    have h2 := abs_le.mp (abs_dataInt_le 𝒟 (a := k / 150) src (k % 150) m)
    have : ((slot 128 k x + 2 ^ 44 : ℕ) : ℤ) < 2 ^ 128 := by push_cast; linarith
    exact_mod_cast this
  simp only [dataGuard, Nat.add_eq, beq_iff_eq] at h
  rw [← hpack, guardOffset, packSlots_add, guardBits,
    land_packSlots (fun k hk ↦ hb k hk) (fun _ _ ↦ guardSlot_lt 128 45)] at h
  have hk' := congrArg (slot 128 k) h
  rw [slot_packed_eq (f := fun k ↦ Nat.land (slot 128 k x + 2 ^ 44) (guardSlot 128 45))
      (fun k hk ↦ lt_of_le_of_lt Nat.and_le_left (hb k hk)), guardTop,
    slot_packed_eq (f := fun _ ↦ 2 ^ 127) (fun _ _ ↦ by norm_num), ite_eq_left hk,
    ite_eq_left hk] at hk'
  have hg := guard_slot (hb k hk) hk'
  have h1 := hslot k hk
  have : |dataInt 𝒟 (k / 150) src (k % 150) m| ≤ 2 ^ 44 := by
    rw [abs_le]
    have hl : ((2 ^ 127 : ℕ) : ℤ) ≤ ((slot 128 k x + 2 ^ 44 : ℕ) : ℤ) := by exact_mod_cast hg.1
    have hu : ((slot 128 k x + 2 ^ 44 : ℕ) : ℤ) < ((2 ^ 127 + 2 ^ 45 : ℕ) : ℤ) := by
      exact_mod_cast hg.2
    push_cast at hl hu
    constructor <;> linarith
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

/-! ### The data rows of a family -/

/-- The rows `T` hold the data of the family `𝒟`: on the rows `m < srcRows 300 src` of the
sources `src < 3` they are the fast rows, which pass the bound check, and elsewhere the zero
row. -/
structure IsDataTable (T : ℕ → ℕ → ℕ) : Prop where
  /-- The rows of the sources are the fast rows. -/
  eq : ∀ {src}, src < 3 → ∀ {m}, m < srcRows 300 src → T src m = dataFast 𝒟 src m
  /-- The fast rows of the sources pass the bound check. -/
  guard : ∀ {src}, src < 3 → ∀ {m}, m < srcRows 300 src → dataGuard (dataFast 𝒟 src m) = true
  /-- The other rows are zero. -/
  zero : ∀ {src m}, ¬ (src < 3 ∧ m < srcRows 300 src) → T src m = energyZeroData

/-- The data rows from the lookups `T₀`, `T₁`, `T₂` of the rows of the three sources, the zero
row outside. -/
def dataTable (T₀ T₁ T₂ : ℕ → ℕ) (src m : ℕ) : ℕ :=
  if src = 0 ∧ m < 301 then T₀ m
  else if src = 1 ∧ m < 302 then T₁ m
  else if src = 2 ∧ m < 301 then T₂ m
  else energyZeroData

variable {𝒟}

/-- A lookup that agrees with the fast rows of a source on `[lo, lo + n)`, where they pass the
bound check, at every row of the range. -/
theorem dataRow_of_part {src lo n : ℕ} {T : ℕ → ℕ}
    (h : ∀ j : Fin n, T (lo + j) = dataFast 𝒟 src (lo + j) ∧ dataGuard (T (lo + j)) = true)
    {m : ℕ} (h₁ : lo ≤ m) (h₂ : m < lo + n) :
    T m = dataFast 𝒟 src m ∧ dataGuard (T m) = true := by
  have := h ⟨m - lo, by omega⟩
  simp only at this
  rwa [Nat.add_sub_cancel' h₁] at this

/-- The lookups of the three sources that agree with the fast rows, which pass the bound check,
give the data rows of the family. -/
theorem isDataTable_dataTable {T₀ T₁ T₂ : ℕ → ℕ}
    (h₀ : ∀ m < 301, T₀ m = dataFast 𝒟 0 m ∧ dataGuard (T₀ m) = true)
    (h₁ : ∀ m < 302, T₁ m = dataFast 𝒟 1 m ∧ dataGuard (T₁ m) = true)
    (h₂ : ∀ m < 301, T₂ m = dataFast 𝒟 2 m ∧ dataGuard (T₂ m) = true) :
    IsDataTable 𝒟 (dataTable T₀ T₁ T₂) := by
  have key : ∀ {src}, src < 3 → ∀ {m}, m < srcRows 300 src →
      dataTable T₀ T₁ T₂ src m = dataFast 𝒟 src m ∧
        dataGuard (dataTable T₀ T₁ T₂ src m) = true := fun {src} hs {m} hm ↦ by
    unfold dataTable
    unfold srcRows at hm
    interval_cases src <;> norm_num at hm
    · rw [ite_eq_left ⟨rfl, hm⟩]; exact h₀ m hm
    · rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hm⟩]; exact h₁ m hm
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, hm⟩]
      exact h₂ m hm
  refine ⟨fun {_} hs {_} hm ↦ (key hs hm).1, fun {_} hs {_} hm ↦ (key hs hm).1 ▸ (key hs hm).2,
    fun {src m} h ↦ ?_⟩
  unfold dataTable srcRows at *
  rw [ite_eq_right (by split_ifs at h <;> omega), ite_eq_right (by split_ifs at h <;> omega),
    ite_eq_right (by split_ifs at h <;> omega)]

namespace IsDataTable

variable {T : ℕ → ℕ → ℕ} (hT : IsDataTable 𝒟 T)
include hT

/-- The data rows fit `25 · 150` slots of `128` bits. -/
theorem lt (src m : ℕ) : T src m < 2 ^ (128 * (25 * 150)) := by
  by_cases h : src < 3 ∧ m < srcRows 300 src
  · rw [hT.eq h.1 h.2]
    exact dataFast_lt 𝒟 h.1 m
  · rw [hT.zero h, energyZeroData]
    exact biasedPack_lt _ _ _

/-- The slot `150 a + l` of a data row of a source is the entry `dataInt 𝒟 a src l m`, at most
`2^44` in absolute value. -/
theorem signedSlot_eq {src : ℕ} (hs : src < 3) {m : ℕ} (hm : m < srcRows 300 src) {k : ℕ}
    (hk : k < 25 * 150) :
    signedSlot 128 k (T src m) = dataInt 𝒟 (k / 150) src (k % 150) m ∧
      (dataInt 𝒟 (k / 150) src (k % 150) m).natAbs ≤ 2 ^ 44 := by
  have hv := signedSlot_dataFast 𝒟 hs (a := k / 150) (l := k % 150) (by omega)
    (Nat.mod_lt _ (by norm_num)) m
  rw [Nat.div_add_mod k 150] at hv
  rw [hT.eq hs hm, hv]
  refine ⟨rfl, ?_⟩
  rw [← hv]
  exact natAbs_signedSlot_le_of_dataGuard 𝒟 hs (hT.guard hs hm) hk

/-- Every slot of a data row is at most `2^44` in absolute value. -/
theorem natAbs_signedSlot_le (src m : ℕ) {k : ℕ} (hk : k < 25 * 150) :
    (signedSlot 128 k (T src m)).natAbs ≤ 2 ^ 44 := by
  by_cases h : src < 3 ∧ m < srcRows 300 src
  · obtain ⟨h1, h2⟩ := hT.signedSlot_eq h.1 h.2 hk
    rw [h1]
    exact h2
  · rw [hT.zero h, energyZeroData, signedSlot_biasedPack hk
      (fitsSlot_of_natAbs_le (m := 0) le_rfl (by norm_num))]
    simp

/-- An energy kernel with the data rows `T` encodes the fields of the family at `2^37`. -/
theorem dataSpec {K : EnergyKernel} (hM : K.M = 300) (hL : K.L = 150) (hF : K.F = 25)
    (hw : K.w₁ = 128) (hdata : K.data = T) : K.DataSpec 𝒟.fieldN 37 := by
  refine ⟨hM, hL, fun a ha src hs l m hm ↦ ?_⟩
  rw [hF] at ha
  have hk : 150 * a + l < 25 * 150 := by have := l.isLt; omega
  rw [hdata, hw, (hT.signedSlot_eq hs hm hk).1, show (150 * a + l) / 150 = a by omega,
    show (150 * a + l) % 150 = l by omega, dataInt_eq 𝒟 ha hs l m]

end IsDataTable

end NavierStokes.Nonuniqueness.Shifted
