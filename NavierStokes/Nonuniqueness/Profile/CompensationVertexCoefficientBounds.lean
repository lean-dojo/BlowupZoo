/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import
  NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexCoefficientRows0
public import
  NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexCoefficientRows1

/-!
# Grid coefficients of the compensation vertex cover

Every stored coefficient of the vertex cover is an integer within `1` of `2 ^ 32` times the
published coefficient, of absolute value at most `2 ^ 32`
(`compensationVertexCoefficient_approx`). The bound combines the checked stored blocks
(`Certificates.CompensationVertexCoefficientRows0`, `1`), the replays of the grid shards, which
give each published coefficient as `n / 2 ^ 128`, and the rounding of `n / 2 ^ 96`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- A row of `compensationVertexCoefficientRow` holds integers within `1` of `2 ^ 32` times
the grid values `n / 2 ^ 128` of the shard numerators, of absolute value at most `2 ^ 32`. -/
theorem compensationVertexCoefficientRow_approx {w row l : ℕ} (hw : 97 ≤ w) (hw' : w ≤ 129)
    (hl : l < 150) :
    |(signedSlot 66 l (compensationVertexCoefficientRow w row) : ℝ) -
        2 ^ 32 * ((signedSlot w l row : ℝ) / 2 ^ 128)| ≤ 1 ∧
      (signedSlot 66 l (compensationVertexCoefficientRow w row)).natAbs ≤ 2 ^ 32 := by
  set u := CAS.Numerics.slot w l row with hu
  have hu_lt : u < 2 ^ w := slot_lt w l row
  set U := u / 2 ^ 96 with hU
  have hbw : slotBias (w - 96) = 2 ^ (w - 97) := by
    rw [show w - 96 = (w - 97) + 1 by omega, slotBias_succ]
  have hb66 : slotBias 66 = 2 ^ 65 := slotBias_succ 65
  have hbww : slotBias w = 2 ^ (w - 1) := by
    rw [show w = (w - 1) + 1 by omega, slotBias_succ]; simp
  have hpow : (2 : ℕ) ^ (w - 97) ≤ 2 ^ 65 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hUlt : U < 2 ^ (w - 96) := by
    rw [hU, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show w - 96 + 96 = w by omega]
    exact hu_lt
  have hU33 : U < 2 ^ 33 := lt_of_lt_of_le hUlt (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hg : ∀ k < 150, Nat.add (Nat.shiftRight (CAS.Numerics.slot w k row) 96)
      (Nat.sub (slotBias 66) (slotBias (Nat.sub w 96))) < 2 ^ 66 := by
    intro k _
    have hk := slot_lt w k row
    have : CAS.Numerics.slot w k row / 2 ^ 96 < 2 ^ 33 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega))
    change CAS.Numerics.slot w k row >>> 96 + (slotBias 66 - slotBias (w - 96)) < _
    rw [Nat.shiftRight_eq_div_pow, hb66, hbw]
    have : (2 : ℕ) ^ 33 + 2 ^ 65 ≤ 2 ^ 66 := by norm_num
    omega
  have hslot : CAS.Numerics.slot 66 l (compensationVertexCoefficientRow w row) =
      U + (2 ^ 65 - 2 ^ (w - 97)) := by
    unfold compensationVertexCoefficientRow
    rw [slot_packed_eq hg]
    simp only [hl, ↓reduceIte]
    change u >>> 96 + (slotBias 66 - slotBias (w - 96)) = _
    rw [Nat.shiftRight_eq_div_pow, hb66, hbw]
  have hC : (signedSlot 66 l (compensationVertexCoefficientRow w row) : ℤ) =
      (U : ℤ) - 2 ^ (w - 97) := by
    rw [signedSlot, hslot, hb66, Nat.cast_add, Nat.cast_sub hpow]
    push_cast
    ring
  have hn : (signedSlot w l row : ℤ) = (u : ℤ) - 2 ^ (w - 1) := by
    rw [signedSlot, hbww]; push_cast; ring
  have hUle : (U : ℝ) * 2 ^ 96 ≤ u := by exact_mod_cast Nat.div_mul_le_self u (2 ^ 96)
  have hUgt : (u : ℝ) < (U + 1) * 2 ^ 96 := by
    have h := Nat.lt_div_mul_add (a := u) (show 0 < 2 ^ 96 by positivity)
    have h' : u < (U + 1) * 2 ^ 96 := by rw [hU]; linarith
    exact_mod_cast h'
  have hpw : (2 : ℝ) ^ (w - 1) = 2 ^ 96 * 2 ^ (w - 97) := by
    rw [← pow_add, show 96 + (w - 97) = w - 1 by omega]
  constructor
  · rw [show ((signedSlot 66 l (compensationVertexCoefficientRow w row) : ℤ) : ℝ) =
        (U : ℝ) - 2 ^ (w - 97) by exact_mod_cast hC,
      show ((signedSlot w l row : ℤ) : ℝ) = (u : ℝ) - 2 ^ (w - 1) by exact_mod_cast hn, hpw]
    rw [abs_le]
    have h96 : (0 : ℝ) < 2 ^ 96 := by positivity
    constructor
    · have : (u : ℝ) / 2 ^ 96 < U + 1 := by rw [div_lt_iff₀ h96]; linarith
      have e : (2 : ℝ) ^ 32 * (((u : ℝ) - 2 ^ 96 * 2 ^ (w - 97)) / 2 ^ 128) =
          (u : ℝ) / 2 ^ 96 - 2 ^ (w - 97) := by field_simp
      rw [e]; linarith
    · have : (U : ℝ) ≤ (u : ℝ) / 2 ^ 96 := by rw [le_div_iff₀ h96]; linarith
      have e : (2 : ℝ) ^ 32 * (((u : ℝ) - 2 ^ 96 * 2 ^ (w - 97)) / 2 ^ 128) =
          (u : ℝ) / 2 ^ 96 - 2 ^ (w - 97) := by field_simp
      rw [e]; linarith
  · rw [hC]
    have h1 : (2 : ℤ) ^ (w - 97) ≤ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (U : ℤ) < 2 ^ (w - 96) := by exact_mod_cast hUlt
    have h3 : (2 : ℤ) ^ (w - 96) = 2 * 2 ^ (w - 97) := by
      rw [show w - 96 = (w - 97) + 1 by omega, pow_succ]; ring
    have h0 : (0 : ℤ) ≤ U := by positivity
    have : |(U : ℤ) - 2 ^ (w - 97)| ≤ 2 ^ 32 := by rw [abs_le]; constructor <;> linarith
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this


/-- The real value of a shard numerator on the `128`-bit grid. -/
theorem compensationVertex_toRat_eq (n : ℤ) :
    ((FloatLib.Numerics.Interval.BinaryGrid.toRat 128 n : ℚ) : ℝ) = (n : ℝ) / 2 ^ 128 := by
  rw [FloatLib.Numerics.Interval.BinaryGrid.cast_toRat, FloatLib.Numerics.Interval.BinaryGrid.value,
    FloatLib.Numerics.Interval.BinaryGrid.scale_eq_pow]
  push_cast
  norm_num

/-- In compensation entry `A11` (slot `0`), rows `0 ≤ m < 30` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `0`. -/
theorem compensationVertexCoefficient_approx_A11Block0 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (0 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 0 ⟨0 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (0 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 0 (0 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_0 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (0 + r.val) % 30 = r.val by omega, show (0 + r.val) / 30 = 0 by omega]
    rfl
  have hc : publishedCompensation.coefficient 0 ⟨0 + r.val, by omega⟩ l =
      (signedSlot 129 l.val (gridLeafA11Block0.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 0 ⟨0 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A11Block0 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA11_0_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A11` (slot `0`), rows `30 ≤ m < 60` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `30`. -/
theorem compensationVertexCoefficient_approx_A11Block1 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (30 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 0 ⟨30 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (30 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 0 (30 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_1 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (30 + r.val) % 30 = r.val by omega, show (30 + r.val) / 30 = 1 by omega]
    rfl
  have hc : publishedCompensation.coefficient 0 ⟨30 + r.val, by omega⟩ l =
      (signedSlot 120 l.val (gridLeafA11Block1.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 0 ⟨30 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A11Block1 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA11_1_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A11` (slot `0`), rows `60 ≤ m < 90` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `60`. -/
theorem compensationVertexCoefficient_approx_A11Block2 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (60 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 0 ⟨60 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (60 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 0 (60 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_2 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (60 + r.val) % 30 = r.val by omega, show (60 + r.val) / 30 = 2 by omega]
    rfl
  have hc : publishedCompensation.coefficient 0 ⟨60 + r.val, by omega⟩ l =
      (signedSlot 116 l.val (gridLeafA11Block2.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 0 ⟨60 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A11Block2 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA11_2_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A11` (slot `0`), rows `90 ≤ m < 120` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `90`. -/
theorem compensationVertexCoefficient_approx_A11Block3 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (90 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 0 ⟨90 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (90 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 0 (90 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_3 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (90 + r.val) % 30 = r.val by omega, show (90 + r.val) / 30 = 3 by omega]
    rfl
  have hc : publishedCompensation.coefficient 0 ⟨90 + r.val, by omega⟩ l =
      (signedSlot 114 l.val (gridLeafA11Block3.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 0 ⟨90 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A11Block3 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA11_3_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A11` (slot `0`), rows `120 ≤ m < 150` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `120`. -/
theorem compensationVertexCoefficient_approx_A11Block4 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (120 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 0 ⟨120 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (120 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 0 (120 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_4 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (120 + r.val) % 30 = r.val by omega, show (120 + r.val) / 30 = 4 by omega]
    rfl
  have hc : publishedCompensation.coefficient 0 ⟨120 + r.val, by omega⟩ l =
      (signedSlot 113 l.val (gridLeafA11Block4.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 0 ⟨120 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A11Block4 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA11_4_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A11` (slot `0`), rows `150 ≤ m < 180` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `150`. -/
theorem compensationVertexCoefficient_approx_A11Block5 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (150 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 0 ⟨150 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (150 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 0 (150 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_5 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (150 + r.val) % 30 = r.val by omega, show (150 + r.val) / 30 = 5 by omega]
    rfl
  have hc : publishedCompensation.coefficient 0 ⟨150 + r.val, by omega⟩ l =
      (signedSlot 112 l.val (gridLeafA11Block5.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 0 ⟨150 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A11Block5 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA11_5_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A11` (slot `0`), rows `180 ≤ m < 210` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `180`. -/
theorem compensationVertexCoefficient_approx_A11Block6 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (180 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 0 ⟨180 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (180 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 0 (180 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_6 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (180 + r.val) % 30 = r.val by omega, show (180 + r.val) / 30 = 6 by omega]
    rfl
  have hc : publishedCompensation.coefficient 0 ⟨180 + r.val, by omega⟩ l =
      (signedSlot 111 l.val (gridLeafA11Block6.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 0 ⟨180 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A11Block6 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA11_6_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A11` (slot `0`), rows `210 ≤ m < 240` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `210`. -/
theorem compensationVertexCoefficient_approx_A11Block7 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (210 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 0 ⟨210 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (210 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 0 (210 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_7 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (210 + r.val) % 30 = r.val by omega, show (210 + r.val) / 30 = 7 by omega]
    rfl
  have hc : publishedCompensation.coefficient 0 ⟨210 + r.val, by omega⟩ l =
      (signedSlot 110 l.val (gridLeafA11Block7.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 0 ⟨210 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A11Block7 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA11_7_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A11` (slot `0`), rows `240 ≤ m < 270` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `240`. -/
theorem compensationVertexCoefficient_approx_A11Block8 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (240 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 0 ⟨240 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (240 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 0 (240 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_8 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (240 + r.val) % 30 = r.val by omega, show (240 + r.val) / 30 = 8 by omega]
    rfl
  have hc : publishedCompensation.coefficient 0 ⟨240 + r.val, by omega⟩ l =
      (signedSlot 109 l.val (gridLeafA11Block8.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 0 ⟨240 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A11Block8 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA11_8_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A11` (slot `0`), rows `270 ≤ m < 300` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `270`. -/
theorem compensationVertexCoefficient_approx_A11Block9 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (270 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 0 ⟨270 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 (270 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 0 (270 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA11_9 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (270 + r.val) % 30 = r.val by omega, show (270 + r.val) / 30 = 9 by omega]
    rfl
  have hc : publishedCompensation.coefficient 0 ⟨270 + r.val, by omega⟩ l =
      (signedSlot 107 l.val (gridLeafA11Block9.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 0 ⟨270 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A11Block9 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA11_9_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- For all `300` radial and `150` angular indices of compensation entry `A11` (slot `0`),
the stored `66`-bit signed numerator differs from `2^32` times the published real coefficient
by at most `1` and has absolute value at most `2^32`. -/
theorem compensationVertexCoefficient_approx_A11 (m : Fin 300) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 m.val) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 0 m l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 0 m.val)).natAbs ≤ 2 ^ 32 := by
  obtain ⟨m, hm⟩ := m
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 30 ∧ m = 30 * b + r :=
    ⟨m / 30, m % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 30).symm⟩
  have hb : b < 10 := by omega
  interval_cases b
  · exact compensationVertexCoefficient_approx_A11Block0 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A11Block1 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A11Block2 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A11Block3 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A11Block4 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A11Block5 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A11Block6 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A11Block7 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A11Block8 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A11Block9 ⟨r, hr⟩ l

/-- In compensation entry `A12` (slot `1`), rows `0 ≤ m < 30` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `0`. -/
theorem compensationVertexCoefficient_approx_A12Block0 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (0 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 1 ⟨0 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (0 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 1 (0 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_0 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (0 + r.val) % 30 = r.val by omega, show (0 + r.val) / 30 = 0 by omega]
    rfl
  have hc : publishedCompensation.coefficient 1 ⟨0 + r.val, by omega⟩ l =
      (signedSlot 129 l.val (gridLeafA12Block0.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 1 ⟨0 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A12Block0 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA12_0_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A12` (slot `1`), rows `30 ≤ m < 60` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `30`. -/
theorem compensationVertexCoefficient_approx_A12Block1 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (30 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 1 ⟨30 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (30 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 1 (30 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_1 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (30 + r.val) % 30 = r.val by omega, show (30 + r.val) / 30 = 1 by omega]
    rfl
  have hc : publishedCompensation.coefficient 1 ⟨30 + r.val, by omega⟩ l =
      (signedSlot 119 l.val (gridLeafA12Block1.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 1 ⟨30 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A12Block1 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA12_1_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A12` (slot `1`), rows `60 ≤ m < 90` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `60`. -/
theorem compensationVertexCoefficient_approx_A12Block2 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (60 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 1 ⟨60 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (60 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 1 (60 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_2 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (60 + r.val) % 30 = r.val by omega, show (60 + r.val) / 30 = 2 by omega]
    rfl
  have hc : publishedCompensation.coefficient 1 ⟨60 + r.val, by omega⟩ l =
      (signedSlot 114 l.val (gridLeafA12Block2.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 1 ⟨60 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A12Block2 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA12_2_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A12` (slot `1`), rows `90 ≤ m < 120` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `90`. -/
theorem compensationVertexCoefficient_approx_A12Block3 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (90 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 1 ⟨90 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (90 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 1 (90 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_3 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (90 + r.val) % 30 = r.val by omega, show (90 + r.val) / 30 = 3 by omega]
    rfl
  have hc : publishedCompensation.coefficient 1 ⟨90 + r.val, by omega⟩ l =
      (signedSlot 112 l.val (gridLeafA12Block3.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 1 ⟨90 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A12Block3 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA12_3_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A12` (slot `1`), rows `120 ≤ m < 150` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `120`. -/
theorem compensationVertexCoefficient_approx_A12Block4 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (120 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 1 ⟨120 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (120 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 1 (120 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_4 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (120 + r.val) % 30 = r.val by omega, show (120 + r.val) / 30 = 4 by omega]
    rfl
  have hc : publishedCompensation.coefficient 1 ⟨120 + r.val, by omega⟩ l =
      (signedSlot 111 l.val (gridLeafA12Block4.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 1 ⟨120 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A12Block4 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA12_4_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A12` (slot `1`), rows `150 ≤ m < 180` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `150`. -/
theorem compensationVertexCoefficient_approx_A12Block5 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (150 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 1 ⟨150 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (150 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 1 (150 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_5 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (150 + r.val) % 30 = r.val by omega, show (150 + r.val) / 30 = 5 by omega]
    rfl
  have hc : publishedCompensation.coefficient 1 ⟨150 + r.val, by omega⟩ l =
      (signedSlot 110 l.val (gridLeafA12Block5.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 1 ⟨150 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A12Block5 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA12_5_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A12` (slot `1`), rows `180 ≤ m < 210` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `180`. -/
theorem compensationVertexCoefficient_approx_A12Block6 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (180 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 1 ⟨180 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (180 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 1 (180 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_6 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (180 + r.val) % 30 = r.val by omega, show (180 + r.val) / 30 = 6 by omega]
    rfl
  have hc : publishedCompensation.coefficient 1 ⟨180 + r.val, by omega⟩ l =
      (signedSlot 109 l.val (gridLeafA12Block6.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 1 ⟨180 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A12Block6 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA12_6_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A12` (slot `1`), rows `210 ≤ m < 240` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `210`. -/
theorem compensationVertexCoefficient_approx_A12Block7 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (210 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 1 ⟨210 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (210 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 1 (210 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_7 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (210 + r.val) % 30 = r.val by omega, show (210 + r.val) / 30 = 7 by omega]
    rfl
  have hc : publishedCompensation.coefficient 1 ⟨210 + r.val, by omega⟩ l =
      (signedSlot 108 l.val (gridLeafA12Block7.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 1 ⟨210 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A12Block7 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA12_7_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A12` (slot `1`), rows `240 ≤ m < 270` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `240`. -/
theorem compensationVertexCoefficient_approx_A12Block8 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (240 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 1 ⟨240 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (240 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 1 (240 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_8 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (240 + r.val) % 30 = r.val by omega, show (240 + r.val) / 30 = 8 by omega]
    rfl
  have hc : publishedCompensation.coefficient 1 ⟨240 + r.val, by omega⟩ l =
      (signedSlot 107 l.val (gridLeafA12Block8.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 1 ⟨240 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A12Block8 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA12_8_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A12` (slot `1`), rows `270 ≤ m < 300` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `270`. -/
theorem compensationVertexCoefficient_approx_A12Block9 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (270 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 1 ⟨270 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 (270 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 1 (270 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA12_9 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (270 + r.val) % 30 = r.val by omega, show (270 + r.val) / 30 = 9 by omega]
    rfl
  have hc : publishedCompensation.coefficient 1 ⟨270 + r.val, by omega⟩ l =
      (signedSlot 105 l.val (gridLeafA12Block9.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 1 ⟨270 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A12Block9 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA12_9_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- For all `300` radial and `150` angular indices of compensation entry `A12` (slot `1`),
the stored `66`-bit signed numerator differs from `2^32` times the published real coefficient
by at most `1` and has absolute value at most `2^32`. -/
theorem compensationVertexCoefficient_approx_A12 (m : Fin 300) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 m.val) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 1 m l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 1 m.val)).natAbs ≤ 2 ^ 32 := by
  obtain ⟨m, hm⟩ := m
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 30 ∧ m = 30 * b + r :=
    ⟨m / 30, m % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 30).symm⟩
  have hb : b < 10 := by omega
  interval_cases b
  · exact compensationVertexCoefficient_approx_A12Block0 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A12Block1 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A12Block2 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A12Block3 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A12Block4 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A12Block5 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A12Block6 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A12Block7 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A12Block8 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A12Block9 ⟨r, hr⟩ l

/-- In compensation entry `A13` (slot `2`), rows `0 ≤ m < 30` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `0`. -/
theorem compensationVertexCoefficient_approx_A13Block0 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (0 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 2 ⟨0 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (0 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 2 (0 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_0 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (0 + r.val) % 30 = r.val by omega, show (0 + r.val) / 30 = 0 by omega]
    rfl
  have hc : publishedCompensation.coefficient 2 ⟨0 + r.val, by omega⟩ l =
      (signedSlot 125 l.val (gridLeafA13Block0.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 2 ⟨0 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A13Block0 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA13_0_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A13` (slot `2`), rows `30 ≤ m < 60` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `30`. -/
theorem compensationVertexCoefficient_approx_A13Block1 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (30 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 2 ⟨30 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (30 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 2 (30 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_1 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (30 + r.val) % 30 = r.val by omega, show (30 + r.val) / 30 = 1 by omega]
    rfl
  have hc : publishedCompensation.coefficient 2 ⟨30 + r.val, by omega⟩ l =
      (signedSlot 118 l.val (gridLeafA13Block1.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 2 ⟨30 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A13Block1 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA13_1_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A13` (slot `2`), rows `60 ≤ m < 90` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `60`. -/
theorem compensationVertexCoefficient_approx_A13Block2 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (60 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 2 ⟨60 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (60 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 2 (60 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_2 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (60 + r.val) % 30 = r.val by omega, show (60 + r.val) / 30 = 2 by omega]
    rfl
  have hc : publishedCompensation.coefficient 2 ⟨60 + r.val, by omega⟩ l =
      (signedSlot 116 l.val (gridLeafA13Block2.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 2 ⟨60 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A13Block2 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA13_2_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A13` (slot `2`), rows `90 ≤ m < 120` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `90`. -/
theorem compensationVertexCoefficient_approx_A13Block3 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (90 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 2 ⟨90 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (90 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 2 (90 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_3 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (90 + r.val) % 30 = r.val by omega, show (90 + r.val) / 30 = 3 by omega]
    rfl
  have hc : publishedCompensation.coefficient 2 ⟨90 + r.val, by omega⟩ l =
      (signedSlot 114 l.val (gridLeafA13Block3.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 2 ⟨90 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A13Block3 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA13_3_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A13` (slot `2`), rows `120 ≤ m < 150` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `120`. -/
theorem compensationVertexCoefficient_approx_A13Block4 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (120 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 2 ⟨120 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (120 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 2 (120 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_4 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (120 + r.val) % 30 = r.val by omega, show (120 + r.val) / 30 = 4 by omega]
    rfl
  have hc : publishedCompensation.coefficient 2 ⟨120 + r.val, by omega⟩ l =
      (signedSlot 112 l.val (gridLeafA13Block4.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 2 ⟨120 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A13Block4 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA13_4_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A13` (slot `2`), rows `150 ≤ m < 180` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `150`. -/
theorem compensationVertexCoefficient_approx_A13Block5 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (150 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 2 ⟨150 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (150 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 2 (150 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_5 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (150 + r.val) % 30 = r.val by omega, show (150 + r.val) / 30 = 5 by omega]
    rfl
  have hc : publishedCompensation.coefficient 2 ⟨150 + r.val, by omega⟩ l =
      (signedSlot 111 l.val (gridLeafA13Block5.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 2 ⟨150 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A13Block5 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA13_5_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A13` (slot `2`), rows `180 ≤ m < 210` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `180`. -/
theorem compensationVertexCoefficient_approx_A13Block6 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (180 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 2 ⟨180 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (180 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 2 (180 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_6 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (180 + r.val) % 30 = r.val by omega, show (180 + r.val) / 30 = 6 by omega]
    rfl
  have hc : publishedCompensation.coefficient 2 ⟨180 + r.val, by omega⟩ l =
      (signedSlot 110 l.val (gridLeafA13Block6.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 2 ⟨180 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A13Block6 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA13_6_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A13` (slot `2`), rows `210 ≤ m < 240` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `210`. -/
theorem compensationVertexCoefficient_approx_A13Block7 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (210 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 2 ⟨210 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (210 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 2 (210 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_7 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (210 + r.val) % 30 = r.val by omega, show (210 + r.val) / 30 = 7 by omega]
    rfl
  have hc : publishedCompensation.coefficient 2 ⟨210 + r.val, by omega⟩ l =
      (signedSlot 108 l.val (gridLeafA13Block7.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 2 ⟨210 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A13Block7 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA13_7_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A13` (slot `2`), rows `240 ≤ m < 270` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `240`. -/
theorem compensationVertexCoefficient_approx_A13Block8 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (240 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 2 ⟨240 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (240 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 2 (240 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_8 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (240 + r.val) % 30 = r.val by omega, show (240 + r.val) / 30 = 8 by omega]
    rfl
  have hc : publishedCompensation.coefficient 2 ⟨240 + r.val, by omega⟩ l =
      (signedSlot 107 l.val (gridLeafA13Block8.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 2 ⟨240 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A13Block8 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA13_8_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A13` (slot `2`), rows `270 ≤ m < 300` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `270`. -/
theorem compensationVertexCoefficient_approx_A13Block9 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (270 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 2 ⟨270 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 (270 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 2 (270 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA13_9 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (270 + r.val) % 30 = r.val by omega, show (270 + r.val) / 30 = 9 by omega]
    rfl
  have hc : publishedCompensation.coefficient 2 ⟨270 + r.val, by omega⟩ l =
      (signedSlot 106 l.val (gridLeafA13Block9.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 2 ⟨270 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A13Block9 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA13_9_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- For all `300` radial and `150` angular indices of compensation entry `A13` (slot `2`),
the stored `66`-bit signed numerator differs from `2^32` times the published real coefficient
by at most `1` and has absolute value at most `2^32`. -/
theorem compensationVertexCoefficient_approx_A13 (m : Fin 300) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 m.val) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 2 m l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 2 m.val)).natAbs ≤ 2 ^ 32 := by
  obtain ⟨m, hm⟩ := m
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 30 ∧ m = 30 * b + r :=
    ⟨m / 30, m % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 30).symm⟩
  have hb : b < 10 := by omega
  interval_cases b
  · exact compensationVertexCoefficient_approx_A13Block0 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A13Block1 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A13Block2 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A13Block3 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A13Block4 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A13Block5 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A13Block6 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A13Block7 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A13Block8 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A13Block9 ⟨r, hr⟩ l

/-- In compensation entry `A22` (slot `3`), rows `0 ≤ m < 30` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `0`. -/
theorem compensationVertexCoefficient_approx_A22Block0 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (0 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 3 ⟨0 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (0 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 3 (0 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA22_0 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (0 + r.val) % 30 = r.val by omega, show (0 + r.val) / 30 = 0 by omega]
    rfl
  have hc : publishedCompensation.coefficient 3 ⟨0 + r.val, by omega⟩ l =
      (signedSlot 129 l.val (gridLeafA22Block0.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 3 ⟨0 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A22Block0 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA22_0_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A22` (slot `3`), rows `30 ≤ m < 60` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `30`. -/
theorem compensationVertexCoefficient_approx_A22Block1 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (30 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 3 ⟨30 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (30 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 3 (30 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA22_1 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (30 + r.val) % 30 = r.val by omega, show (30 + r.val) / 30 = 1 by omega]
    rfl
  have hc : publishedCompensation.coefficient 3 ⟨30 + r.val, by omega⟩ l =
      (signedSlot 119 l.val (gridLeafA22Block1.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 3 ⟨30 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A22Block1 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA22_1_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A22` (slot `3`), rows `60 ≤ m < 90` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `60`. -/
theorem compensationVertexCoefficient_approx_A22Block2 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (60 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 3 ⟨60 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (60 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 3 (60 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA22_2 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (60 + r.val) % 30 = r.val by omega, show (60 + r.val) / 30 = 2 by omega]
    rfl
  have hc : publishedCompensation.coefficient 3 ⟨60 + r.val, by omega⟩ l =
      (signedSlot 116 l.val (gridLeafA22Block2.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 3 ⟨60 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A22Block2 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA22_2_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A22` (slot `3`), rows `90 ≤ m < 120` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `90`. -/
theorem compensationVertexCoefficient_approx_A22Block3 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (90 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 3 ⟨90 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (90 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 3 (90 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA22_3 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (90 + r.val) % 30 = r.val by omega, show (90 + r.val) / 30 = 3 by omega]
    rfl
  have hc : publishedCompensation.coefficient 3 ⟨90 + r.val, by omega⟩ l =
      (signedSlot 114 l.val (gridLeafA22Block3.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 3 ⟨90 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A22Block3 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA22_3_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A22` (slot `3`), rows `120 ≤ m < 150` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `120`. -/
theorem compensationVertexCoefficient_approx_A22Block4 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (120 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 3 ⟨120 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (120 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 3 (120 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA22_4 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (120 + r.val) % 30 = r.val by omega, show (120 + r.val) / 30 = 4 by omega]
    rfl
  have hc : publishedCompensation.coefficient 3 ⟨120 + r.val, by omega⟩ l =
      (signedSlot 112 l.val (gridLeafA22Block4.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 3 ⟨120 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A22Block4 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA22_4_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A22` (slot `3`), rows `150 ≤ m < 180` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `150`. -/
theorem compensationVertexCoefficient_approx_A22Block5 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (150 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 3 ⟨150 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (150 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 3 (150 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA22_5 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (150 + r.val) % 30 = r.val by omega, show (150 + r.val) / 30 = 5 by omega]
    rfl
  have hc : publishedCompensation.coefficient 3 ⟨150 + r.val, by omega⟩ l =
      (signedSlot 111 l.val (gridLeafA22Block5.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 3 ⟨150 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A22Block5 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA22_5_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A22` (slot `3`), rows `180 ≤ m < 210` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `180`. -/
theorem compensationVertexCoefficient_approx_A22Block6 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (180 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 3 ⟨180 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (180 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 3 (180 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA22_6 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (180 + r.val) % 30 = r.val by omega, show (180 + r.val) / 30 = 6 by omega]
    rfl
  have hc : publishedCompensation.coefficient 3 ⟨180 + r.val, by omega⟩ l =
      (signedSlot 110 l.val (gridLeafA22Block6.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 3 ⟨180 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A22Block6 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA22_6_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A22` (slot `3`), rows `210 ≤ m < 240` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `210`. -/
theorem compensationVertexCoefficient_approx_A22Block7 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (210 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 3 ⟨210 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (210 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 3 (210 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA22_7 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (210 + r.val) % 30 = r.val by omega, show (210 + r.val) / 30 = 7 by omega]
    rfl
  have hc : publishedCompensation.coefficient 3 ⟨210 + r.val, by omega⟩ l =
      (signedSlot 109 l.val (gridLeafA22Block7.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 3 ⟨210 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A22Block7 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA22_7_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A22` (slot `3`), rows `240 ≤ m < 270` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `240`. -/
theorem compensationVertexCoefficient_approx_A22Block8 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (240 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 3 ⟨240 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (240 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 3 (240 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA22_8 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (240 + r.val) % 30 = r.val by omega, show (240 + r.val) / 30 = 8 by omega]
    rfl
  have hc : publishedCompensation.coefficient 3 ⟨240 + r.val, by omega⟩ l =
      (signedSlot 108 l.val (gridLeafA22Block8.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 3 ⟨240 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A22Block8 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA22_8_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A22` (slot `3`), rows `270 ≤ m < 300` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `270`. -/
theorem compensationVertexCoefficient_approx_A22Block9 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (270 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 3 ⟨270 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 (270 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 3 (270 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA22_9 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (270 + r.val) % 30 = r.val by omega, show (270 + r.val) / 30 = 9 by omega]
    rfl
  have hc : publishedCompensation.coefficient 3 ⟨270 + r.val, by omega⟩ l =
      (signedSlot 106 l.val (gridLeafA22Block9.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 3 ⟨270 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A22Block9 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA22_9_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- For all `300` radial and `150` angular indices of compensation entry `A22` (slot `3`),
the stored `66`-bit signed numerator differs from `2^32` times the published real coefficient
by at most `1` and has absolute value at most `2^32`. -/
theorem compensationVertexCoefficient_approx_A22 (m : Fin 300) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 m.val) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 3 m l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 3 m.val)).natAbs ≤ 2 ^ 32 := by
  obtain ⟨m, hm⟩ := m
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 30 ∧ m = 30 * b + r :=
    ⟨m / 30, m % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 30).symm⟩
  have hb : b < 10 := by omega
  interval_cases b
  · exact compensationVertexCoefficient_approx_A22Block0 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A22Block1 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A22Block2 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A22Block3 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A22Block4 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A22Block5 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A22Block6 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A22Block7 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A22Block8 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A22Block9 ⟨r, hr⟩ l

/-- In compensation entry `A23` (slot `4`), rows `0 ≤ m < 30` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `0`. -/
theorem compensationVertexCoefficient_approx_A23Block0 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (0 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 4 ⟨0 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (0 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 4 (0 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA23_0 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (0 + r.val) % 30 = r.val by omega, show (0 + r.val) / 30 = 0 by omega]
    rfl
  have hc : publishedCompensation.coefficient 4 ⟨0 + r.val, by omega⟩ l =
      (signedSlot 125 l.val (gridLeafA23Block0.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 4 ⟨0 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A23Block0 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA23_0_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A23` (slot `4`), rows `30 ≤ m < 60` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `30`. -/
theorem compensationVertexCoefficient_approx_A23Block1 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (30 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 4 ⟨30 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (30 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 4 (30 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA23_1 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (30 + r.val) % 30 = r.val by omega, show (30 + r.val) / 30 = 1 by omega]
    rfl
  have hc : publishedCompensation.coefficient 4 ⟨30 + r.val, by omega⟩ l =
      (signedSlot 119 l.val (gridLeafA23Block1.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 4 ⟨30 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A23Block1 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA23_1_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A23` (slot `4`), rows `60 ≤ m < 90` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `60`. -/
theorem compensationVertexCoefficient_approx_A23Block2 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (60 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 4 ⟨60 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (60 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 4 (60 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA23_2 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (60 + r.val) % 30 = r.val by omega, show (60 + r.val) / 30 = 2 by omega]
    rfl
  have hc : publishedCompensation.coefficient 4 ⟨60 + r.val, by omega⟩ l =
      (signedSlot 116 l.val (gridLeafA23Block2.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 4 ⟨60 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A23Block2 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA23_2_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A23` (slot `4`), rows `90 ≤ m < 120` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `90`. -/
theorem compensationVertexCoefficient_approx_A23Block3 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (90 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 4 ⟨90 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (90 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 4 (90 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA23_3 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (90 + r.val) % 30 = r.val by omega, show (90 + r.val) / 30 = 3 by omega]
    rfl
  have hc : publishedCompensation.coefficient 4 ⟨90 + r.val, by omega⟩ l =
      (signedSlot 114 l.val (gridLeafA23Block3.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 4 ⟨90 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A23Block3 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA23_3_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A23` (slot `4`), rows `120 ≤ m < 150` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `120`. -/
theorem compensationVertexCoefficient_approx_A23Block4 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (120 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 4 ⟨120 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (120 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 4 (120 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA23_4 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (120 + r.val) % 30 = r.val by omega, show (120 + r.val) / 30 = 4 by omega]
    rfl
  have hc : publishedCompensation.coefficient 4 ⟨120 + r.val, by omega⟩ l =
      (signedSlot 112 l.val (gridLeafA23Block4.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 4 ⟨120 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A23Block4 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA23_4_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A23` (slot `4`), rows `150 ≤ m < 180` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `150`. -/
theorem compensationVertexCoefficient_approx_A23Block5 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (150 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 4 ⟨150 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (150 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 4 (150 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA23_5 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (150 + r.val) % 30 = r.val by omega, show (150 + r.val) / 30 = 5 by omega]
    rfl
  have hc : publishedCompensation.coefficient 4 ⟨150 + r.val, by omega⟩ l =
      (signedSlot 111 l.val (gridLeafA23Block5.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 4 ⟨150 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A23Block5 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA23_5_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A23` (slot `4`), rows `180 ≤ m < 210` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `180`. -/
theorem compensationVertexCoefficient_approx_A23Block6 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (180 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 4 ⟨180 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (180 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 4 (180 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA23_6 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (180 + r.val) % 30 = r.val by omega, show (180 + r.val) / 30 = 6 by omega]
    rfl
  have hc : publishedCompensation.coefficient 4 ⟨180 + r.val, by omega⟩ l =
      (signedSlot 110 l.val (gridLeafA23Block6.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 4 ⟨180 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A23Block6 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA23_6_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A23` (slot `4`), rows `210 ≤ m < 240` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `210`. -/
theorem compensationVertexCoefficient_approx_A23Block7 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (210 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 4 ⟨210 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (210 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 4 (210 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA23_7 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (210 + r.val) % 30 = r.val by omega, show (210 + r.val) / 30 = 7 by omega]
    rfl
  have hc : publishedCompensation.coefficient 4 ⟨210 + r.val, by omega⟩ l =
      (signedSlot 109 l.val (gridLeafA23Block7.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 4 ⟨210 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A23Block7 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA23_7_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A23` (slot `4`), rows `240 ≤ m < 270` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `240`. -/
theorem compensationVertexCoefficient_approx_A23Block8 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (240 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 4 ⟨240 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (240 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 4 (240 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA23_8 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (240 + r.val) % 30 = r.val by omega, show (240 + r.val) / 30 = 8 by omega]
    rfl
  have hc : publishedCompensation.coefficient 4 ⟨240 + r.val, by omega⟩ l =
      (signedSlot 108 l.val (gridLeafA23Block8.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 4 ⟨240 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A23Block8 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA23_8_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A23` (slot `4`), rows `270 ≤ m < 300` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `270`. -/
theorem compensationVertexCoefficient_approx_A23Block9 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (270 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 4 ⟨270 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 (270 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 4 (270 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA23_9 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (270 + r.val) % 30 = r.val by omega, show (270 + r.val) / 30 = 9 by omega]
    rfl
  have hc : publishedCompensation.coefficient 4 ⟨270 + r.val, by omega⟩ l =
      (signedSlot 106 l.val (gridLeafA23Block9.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 4 ⟨270 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A23Block9 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA23_9_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- For all `300` radial and `150` angular indices of compensation entry `A23` (slot `4`),
the stored `66`-bit signed numerator differs from `2^32` times the published real coefficient
by at most `1` and has absolute value at most `2^32`. -/
theorem compensationVertexCoefficient_approx_A23 (m : Fin 300) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 m.val) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 4 m l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 4 m.val)).natAbs ≤ 2 ^ 32 := by
  obtain ⟨m, hm⟩ := m
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 30 ∧ m = 30 * b + r :=
    ⟨m / 30, m % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 30).symm⟩
  have hb : b < 10 := by omega
  interval_cases b
  · exact compensationVertexCoefficient_approx_A23Block0 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A23Block1 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A23Block2 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A23Block3 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A23Block4 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A23Block5 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A23Block6 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A23Block7 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A23Block8 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A23Block9 ⟨r, hr⟩ l

/-- In compensation entry `A33` (slot `5`), rows `0 ≤ m < 30` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `0`. -/
theorem compensationVertexCoefficient_approx_A33Block0 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (0 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 5 ⟨0 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (0 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 5 (0 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA33_0 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (0 + r.val) % 30 = r.val by omega, show (0 + r.val) / 30 = 0 by omega]
    rfl
  have hc : publishedCompensation.coefficient 5 ⟨0 + r.val, by omega⟩ l =
      (signedSlot 124 l.val (gridLeafA33Block0.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 5 ⟨0 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A33Block0 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA33_0_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A33` (slot `5`), rows `30 ≤ m < 60` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `30`. -/
theorem compensationVertexCoefficient_approx_A33Block1 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (30 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 5 ⟨30 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (30 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 5 (30 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA33_1 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (30 + r.val) % 30 = r.val by omega, show (30 + r.val) / 30 = 1 by omega]
    rfl
  have hc : publishedCompensation.coefficient 5 ⟨30 + r.val, by omega⟩ l =
      (signedSlot 116 l.val (gridLeafA33Block1.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 5 ⟨30 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A33Block1 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA33_1_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A33` (slot `5`), rows `60 ≤ m < 90` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `60`. -/
theorem compensationVertexCoefficient_approx_A33Block2 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (60 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 5 ⟨60 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (60 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 5 (60 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA33_2 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (60 + r.val) % 30 = r.val by omega, show (60 + r.val) / 30 = 2 by omega]
    rfl
  have hc : publishedCompensation.coefficient 5 ⟨60 + r.val, by omega⟩ l =
      (signedSlot 113 l.val (gridLeafA33Block2.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 5 ⟨60 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A33Block2 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA33_2_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A33` (slot `5`), rows `90 ≤ m < 120` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `90`. -/
theorem compensationVertexCoefficient_approx_A33Block3 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (90 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 5 ⟨90 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (90 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 5 (90 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA33_3 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (90 + r.val) % 30 = r.val by omega, show (90 + r.val) / 30 = 3 by omega]
    rfl
  have hc : publishedCompensation.coefficient 5 ⟨90 + r.val, by omega⟩ l =
      (signedSlot 112 l.val (gridLeafA33Block3.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 5 ⟨90 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A33Block3 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA33_3_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A33` (slot `5`), rows `120 ≤ m < 150` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `120`. -/
theorem compensationVertexCoefficient_approx_A33Block4 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (120 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 5 ⟨120 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (120 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 5 (120 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA33_4 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (120 + r.val) % 30 = r.val by omega, show (120 + r.val) / 30 = 4 by omega]
    rfl
  have hc : publishedCompensation.coefficient 5 ⟨120 + r.val, by omega⟩ l =
      (signedSlot 110 l.val (gridLeafA33Block4.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 5 ⟨120 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A33Block4 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA33_4_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A33` (slot `5`), rows `150 ≤ m < 180` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `150`. -/
theorem compensationVertexCoefficient_approx_A33Block5 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (150 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 5 ⟨150 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (150 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 5 (150 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA33_5 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (150 + r.val) % 30 = r.val by omega, show (150 + r.val) / 30 = 5 by omega]
    rfl
  have hc : publishedCompensation.coefficient 5 ⟨150 + r.val, by omega⟩ l =
      (signedSlot 109 l.val (gridLeafA33Block5.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 5 ⟨150 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A33Block5 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA33_5_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A33` (slot `5`), rows `180 ≤ m < 210` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `180`. -/
theorem compensationVertexCoefficient_approx_A33Block6 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (180 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 5 ⟨180 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (180 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 5 (180 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA33_6 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (180 + r.val) % 30 = r.val by omega, show (180 + r.val) / 30 = 6 by omega]
    rfl
  have hc : publishedCompensation.coefficient 5 ⟨180 + r.val, by omega⟩ l =
      (signedSlot 108 l.val (gridLeafA33Block6.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 5 ⟨180 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A33Block6 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA33_6_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A33` (slot `5`), rows `210 ≤ m < 240` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `210`. -/
theorem compensationVertexCoefficient_approx_A33Block7 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (210 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 5 ⟨210 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (210 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 5 (210 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA33_7 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (210 + r.val) % 30 = r.val by omega, show (210 + r.val) / 30 = 7 by omega]
    rfl
  have hc : publishedCompensation.coefficient 5 ⟨210 + r.val, by omega⟩ l =
      (signedSlot 107 l.val (gridLeafA33Block7.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 5 ⟨210 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A33Block7 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA33_7_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A33` (slot `5`), rows `240 ≤ m < 270` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `240`. -/
theorem compensationVertexCoefficient_approx_A33Block8 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (240 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 5 ⟨240 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (240 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 5 (240 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA33_8 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (240 + r.val) % 30 = r.val by omega, show (240 + r.val) / 30 = 8 by omega]
    rfl
  have hc : publishedCompensation.coefficient 5 ⟨240 + r.val, by omega⟩ l =
      (signedSlot 106 l.val (gridLeafA33Block8.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 5 ⟨240 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A33Block8 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA33_8_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- In compensation entry `A33` (slot `5`), rows `270 ≤ m < 300` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `270`. -/
theorem compensationVertexCoefficient_approx_A33Block9 (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (270 + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 5 ⟨270 + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 (270 + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt 5 (270 + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlockA33_9 := by
    unfold compensationVertexCoefficientRowAt
    rw [show (270 + r.val) % 30 = r.val by omega, show (270 + r.val) / 30 = 9 by omega]
    rfl
  have hc : publishedCompensation.coefficient 5 ⟨270 + r.val, by omega⟩ l =
      (signedSlot 104 l.val (gridLeafA33Block9.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient 5 ⟨270 + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_A33Block9 r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlockA33_9_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt

/-- For all `300` radial and `150` angular indices of compensation entry `A33` (slot `5`),
the stored `66`-bit signed numerator differs from `2^32` times the published real coefficient
by at most `1` and has absolute value at most `2^32`. -/
theorem compensationVertexCoefficient_approx_A33 (m : Fin 300) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 m.val) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient 5 m l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt 5 m.val)).natAbs ≤ 2 ^ 32 := by
  obtain ⟨m, hm⟩ := m
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 30 ∧ m = 30 * b + r :=
    ⟨m / 30, m % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 30).symm⟩
  have hb : b < 10 := by omega
  interval_cases b
  · exact compensationVertexCoefficient_approx_A33Block0 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A33Block1 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A33Block2 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A33Block3 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A33Block4 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A33Block5 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A33Block6 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A33Block7 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A33Block8 ⟨r, hr⟩ l
  · exact compensationVertexCoefficient_approx_A33Block9 ⟨r, hr⟩ l

/-- **Grid coefficients.** Every stored coefficient of the vertex cover is within `1` of
`2 ^ 32` times the published coefficient and has absolute value at most `2 ^ 32`. -/
theorem compensationVertexCoefficient_approx (slot : Fin 6) (m : Fin 300) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt slot.val m.val) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient slot m l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt slot.val m.val)).natAbs ≤
        2 ^ 32 := by
  fin_cases slot
  · exact compensationVertexCoefficient_approx_A11 m l
  · exact compensationVertexCoefficient_approx_A12 m l
  · exact compensationVertexCoefficient_approx_A13 m l
  · exact compensationVertexCoefficient_approx_A22 m l
  · exact compensationVertexCoefficient_approx_A23 m l
  · exact compensationVertexCoefficient_approx_A33 m l

end NavierStokes.SpectralProfile
