/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyDataFast
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.TableFamily

/-!
# The pressure data rows of a family of stored odd fields

For a `Shifted.TableFamily 𝒟`, the pressure data rows of the residual kernel (for the stored fields
of the route, `Shifted.Zero.family`): `pressFast 𝒟 m` is the packed pressure row of radial index `m`
(the 25 fields side by side, slot `150 a + l` of 128 bits holding `pressureAt 𝒟 a l m`, the pressure
numerator at the precision `2^37`, `signedSlot_pressFast`), computed from the stored pressure rows
of the fields by spreading every stored row (150 slots of 40 bits) to slots of 128 bits, scaling and
rebiasing it (`pressSeg`). Every entry is at most `2^43` (`abs_pressureAt_le`).
-/

@[expose] public section

set_option exponentiation.threshold 20000

namespace NavierStokes.Nonuniqueness.Shifted

open FiniteRank CAS.Numerics Finset Determinant

set_option linter.missingDocs true

/-- The pressure precision of every table of a family is at least `28`. -/
theorem TableFamily.pressurePrecision_ge (𝒟 : TableFamily) (j : Fin 25) :
    28 ≤ (𝒟.tables j).pressurePrecision :=
  (𝒟.pressurePrecision_mem j).1

variable (𝒟 : TableFamily)

/-- The pressure numerator of field `a` at `(m, l)` at the precision `2^37`, zero outside. -/
def pressureAt (a l m : ℕ) : ℤ :=
  if h : a < 25 ∧ m < 300 ∧ l < 150 then
    (𝒟.tables ⟨a, h.1⟩).pressureNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩ *
      2 ^ (37 - (𝒟.tables ⟨a, h.1⟩).pressurePrecision)
  else 0

/-- The pressure row `m` of field `a`, the row of zeros past `300`. -/
def rowP (a m : ℕ) : ℕ :=
  if m < 300 then (𝒟.tablesN a).pressure.getNat m % 2 ^ (40 * 150) else zeroRow40

/-- The precision shift of the pressure array of field `a`. -/
def shP (a : ℕ) : ℕ := 37 - (𝒟.tablesN a).pressurePrecision

/-- The pressure row of field `a` at radial index `m`, slots at `2^127`. -/
def pressSeg (a m : ℕ) : ℕ :=
  Nat.sub (Nat.add (spreadRow (shP 𝒟 a) (rowP 𝒟 a m)) cc128) (spreadRow (shP 𝒟 a) zeroRow40)

/-- The packed pressure row of radial index `m`, by packed operations. -/
def pressFast (m : ℕ) : ℕ := packSlots (128 * 150) 25 fun a ↦ pressSeg 𝒟 a m

/-- A pressure row fits `150` slots of `40` bits. -/
theorem rowP_lt (a m : ℕ) : rowP 𝒟 a m < 2 ^ (40 * 150) := by
  unfold rowP zeroRow40
  split_ifs
  · exact Nat.mod_lt _ (by positivity)
  · exact packSlots_lt fun _ _ ↦ by norm_num

/-- The pressure row slots: the numerators at `2^37` plus `2^(39 + s)`. -/
theorem slot_rowP {a : ℕ} (ha : a < 25) {l : ℕ} (hl : l < 150) (m : ℕ) :
    ((slot 40 l (rowP 𝒟 a m) * 2 ^ shP 𝒟 a : ℕ) : ℤ) = pressureAt 𝒟 a l m + 2 ^ (39 + shP 𝒟 a) := by
  have hT := 𝒟.tablesN_eq ha
  unfold rowP pressureAt shP
  rw [hT]
  by_cases hm : m < 300
  · rw [ite_eq_left hm, dite_eq_left (show a < 25 ∧ m < 300 ∧ l < 150 from ⟨ha, hm, hl⟩),
      slot_mod_two_pow (w := 40) (m := 150) hl]
    have hg := Binary64WordTree.getNat_eq_get (𝒟.tables ⟨a, ha⟩).pressure ⟨m, hm⟩
    simp only at hg
    rw [hg, StoredTables.pressureNumerator, signedSlot, slotBias_succ 39, pow_add]
    push_cast
    ring
  · rw [ite_eq_right hm, dite_eq_right fun h ↦ hm h.2.1, zeroRow40,
      slot_packed_eq (fun _ _ ↦ by norm_num : ∀ k < 150, (fun _ ↦ 2 ^ 39) k < 2 ^ 40),
      ite_eq_left hl, pow_add]
    push_cast
    ring

/-- Every pressure entry is at most `2^43` in absolute value. -/
theorem abs_pressureAt_le (a l m : ℕ) : |pressureAt 𝒟 a l m| ≤ 2 ^ 43 := by
  unfold pressureAt
  split_ifs with h
  · have hn := 𝒟.natAbs_pressureNumerator_le ⟨a, h.1⟩ ⟨m, h.2.1⟩ ⟨l, h.2.2⟩
    have hp := 𝒟.pressurePrecision_ge ⟨a, h.1⟩
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (37 - _))]
    have h1 : |(𝒟.tables ⟨a, h.1⟩).pressureNumerator ⟨m, h.2.1⟩ ⟨l, h.2.2⟩| ≤ 2 ^ 34 := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hn
    have h2 : (2 : ℤ) ^ (37 - (𝒟.tables ⟨a, h.1⟩).pressurePrecision) ≤ 2 ^ 9 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2 : ℤ) ^ 34 * 2 ^ 9 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 ^ 43 := by norm_num
  · simp

/-- The precision shift of a pressure array is at most `9`. -/
theorem shP_le {a : ℕ} (ha : a < 25) : shP 𝒟 a ≤ 9 := by
  have := 𝒟.pressurePrecision_ge ⟨a, ha⟩
  unfold shP; rw [𝒟.tablesN_eq ha]; omega

/-- The spread row of zeros, shifted, stays below the bias row `cc128`. -/
private theorem spreadRow_zero_le {a : ℕ} (ha : a < 25) :
    spreadRow (shP 𝒟 a) zeroRow40 ≤ cc128 := by
  have hs := shP_le 𝒟 ha
  have : (spreadRow (shP 𝒟 a) zeroRow40 : ℤ) ≤ cc128 := by
    rw [spreadRow_cast _ zeroRow40_lt, cc128_cast]
    refine sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [slot_zeroRow40 (mem_range.mp hl), ← pow_add]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast this

/-- The pressure segment as an integer: the entries plus `2^127`, slot by slot. -/
theorem pressSeg_cast {a : ℕ} (ha : a < 25) (m : ℕ) :
    (pressSeg 𝒟 a m : ℤ) = ∑ l ∈ range 150, (pressureAt 𝒟 a l m + 2 ^ 127) * 2 ^ (128 * l) := by
  have hp := spreadRow_zero_le 𝒟 ha
  unfold pressSeg
  simp only [Nat.add_eq, Nat.sub_eq]
  rw [Nat.cast_sub (le_trans hp (Nat.le_add_left _ _)), Nat.cast_add,
    spreadRow_cast _ (rowP_lt 𝒟 a m), spreadRow_cast _ zeroRow40_lt, cc128_cast,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l hl ↦ ?_
  have hl' := mem_range.mp hl
  rw [slot_rowP 𝒟 ha hl' m, slot_zeroRow40 hl']
  push_cast
  ring

/-- Every pressure entry fits a signed slot of `128` bits. -/
private theorem fits_pressureAt (a l m : ℕ) : FitsSlot 128 (pressureAt 𝒟 a l m) :=
  fitsSlot_of_natAbs_le (m := 2 ^ 43) (by
    have := abs_pressureAt_le 𝒟 a l m
    rw [Int.abs_eq_natAbs] at this; exact_mod_cast this) (by norm_num)

/-- The pressure segment is the biased pack of the pressure entries. -/
theorem pressSeg_eq {a : ℕ} (ha : a < 25) (m : ℕ) :
    pressSeg 𝒟 a m = biasedPack 128 150 fun l ↦ pressureAt 𝒟 a l m := by
  have : (pressSeg 𝒟 a m : ℤ) = (biasedPack 128 150 fun l ↦ pressureAt 𝒟 a l m : ℕ) := by
    rw [pressSeg_cast 𝒟 ha m, biasedPack, packSlots_eq_sum, Nat.cast_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Nat.cast_mul, encodeSlot_of_fits (fits_pressureAt 𝒟 a l m), slotBias_succ 127]
    push_cast; ring
  exact_mod_cast this

/-- **The fast pressure rows.** Every signed slot of `pressFast m` is a pressure entry. -/
theorem signedSlot_pressFast {a l : ℕ} (ha : a < 25) (hl : l < 150) (m : ℕ) :
    signedSlot 128 (150 * a + l) (pressFast 𝒟 m) = pressureAt 𝒟 a l m := by
  rw [signedSlot, ← slot_slot_mul hl, pressFast,
    slot_packed_eq (f := fun a ↦ pressSeg 𝒟 a m) (fun a' ha' ↦ by
      rw [pressSeg_eq 𝒟 (by omega)]; exact biasedPack_lt _ _ _),
    ite_eq_left ha, ← signedSlot, pressSeg_eq 𝒟 ha]
  exact signedSlot_biasedPack (f := fun l ↦ pressureAt 𝒟 a l m) hl (fits_pressureAt 𝒟 _ _ _)

/-- A fast pressure row fits `25 · 150` slots of `128` bits. -/
theorem pressFast_lt (m : ℕ) : pressFast 𝒟 m < 2 ^ (128 * (25 * 150)) := by
  rw [show 128 * (25 * 150) = 128 * 150 * 25 by norm_num]
  exact packSlots_lt fun a ha ↦ by rw [pressSeg_eq 𝒟 ha]; exact biasedPack_lt _ _ _

end NavierStokes.Nonuniqueness.Shifted
