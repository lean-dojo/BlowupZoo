/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientColumnMoments
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientColumnChecks

/-!
# Certified bounds of the derivative moments of the frozen gradient tables

The column checks identify the stored column sums with the sums of the integer cells
(`radialMomentNat_eq`, `swirlMomentNat_eq`), so every coefficient moment of the frozen gradient
tables is an explicit natural number over its denominator (`gradientMoment_zero_zero_eq` and
its companions; the entry `(2, 1)` carries the extra factor `2l + 1` of its angular frequency).
A kernel comparison of these numbers with the six-digit decimals of `gradientMomentBound`
bounds the 54 moments of order `a + b ≤ 2` (`gradientMoment_le`), and with
`abs_mixedDeriv_gradientTrig_le` every mixed partial derivative `∂_β^a ∂_θ^b` of order at most
two of every entry of the frozen gradient table (`abs_mixedDeriv_gradientTrig_le_bound`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics Finset CompactifiedTrig Nonuniqueness

/-- `∑_j (2j) ^ b 2 ^ a S(j, e, a)` for the stored radial column sums `S`. -/
def radialMomentNat (e a b : ℕ) : ℕ :=
  natSum 151 fun j ↦ (2 * j) ^ b * 2 ^ a *
    (slot 1200 (15 * j + (3 * e + a)) gradientRadialSumsLiteral - slotBias 1200)

/-- `∑_l (2l + 1) ^ (b + p) 2 ^ a S(l, e, a)` for the stored swirl column sums `S`. -/
def swirlMomentNat (p e a b : ℕ) : ℕ :=
  natSum 150 fun l ↦ (2 * l + 1) ^ (b + p) * 2 ^ a *
    (slot 1200 (9 * l + (3 * e + a)) gradientSwirlSumsLiteral - slotBias 1200)

/-- The decoded radial moment is exactly the weighted sum of the absolute integer
cells over 151 angular columns and 1203 radial indices, for the three stored radial orders. -/
theorem radialMomentNat_eq {e a : ℕ} (he : e < 5) (ha : a < 3) (b : ℕ) :
    (radialMomentNat e a b : ℝ) = ∑ j ∈ range 151, (2 * j : ℝ) ^ b * 2 ^ a *
      ((∑ i ∈ range 1203, (radialCellValue e j i).natAbs * i ^ a : ℕ) : ℝ) := by
  rw [radialMomentNat, natSum_eq_sum]
  push_cast
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  have h := sum_eq_gradientRadialStoredSum (by omega) (gradientRadialColumnCheck_all hj') he ha
  rw [gradientRadialStoredSum, signedSlot] at h
  have h2 : slot 1200 (15 * j + (3 * e + a)) gradientRadialSumsLiteral - slotBias 1200 =
      ∑ i ∈ range 1203, (radialCellValue e j i).natAbs * i ^ a := by omega
  rw [h2]
  push_cast
  ring

/-- The decoded swirl moment is exactly the weighted sum over 150 angular columns and
1203 radial indices, retaining the extra angular power `p` and the three stored radial orders. -/
theorem swirlMomentNat_eq {e a : ℕ} (he : e < 3) (ha : a < 3) (p b : ℕ) :
    (swirlMomentNat p e a b : ℝ) = ∑ l ∈ range 150, ((2 * l + 1 : ℕ) : ℝ) ^ p *
      (2 * l + 1 : ℝ) ^ b * 2 ^ a *
        ((∑ i ∈ range 1203, (swirlCellValue e l i).natAbs * i ^ a : ℕ) : ℝ) := by
  rw [swirlMomentNat, natSum_eq_sum]
  push_cast
  refine sum_congr rfl fun l hl ↦ ?_
  have hl' := mem_range.mp hl
  have h := sum_eq_gradientSwirlStoredSum hl' (gradientSwirlColumnCheck_all hl') he ha
  rw [gradientSwirlStoredSum, signedSlot] at h
  have h2 : slot 1200 (9 * l + (3 * e + a)) gradientSwirlSumsLiteral - slotBias 1200 =
      ∑ i ∈ range 1203, (swirlCellValue e l i).natAbs * i ^ a := by omega
  rw [h2]
  push_cast
  ring

set_option exponentiation.threshold 1000 in
/-- The coefficient moment of entry `(0,0)` is `radialMomentNat 0` divided by
`88 * 2^736`. The radial order is below three; the angular order is arbitrary. -/
theorem gradientMoment_zero_zero_eq {a : ℕ} (ha : a < 3) (b : ℕ) :
    gradientMoment 0 0 a b =
      (radialMomentNat 0 a b : ℝ) / ((88 * 2 ^ 736 : ℚ) : ℝ) := by
  rw [gradientMoment_eq_rational, moment_gradient_zero_zero, radialMomentNat_eq (by norm_num) ha]
  simp only [radialCellValue, ↓reduceIte]

set_option exponentiation.threshold 1000 in
/-- The coefficient moment of entry `(1,0)` is `radialMomentNat 1` divided by
`88 * polarScale * 2^736`. The radial order is below three; the angular order is arbitrary. -/
theorem gradientMoment_one_zero_eq {a : ℕ} (ha : a < 3) (b : ℕ) :
    gradientMoment 1 0 a b =
      (radialMomentNat 1 a b : ℝ) / ((88 * polarScale * 2 ^ 736 : ℚ) : ℝ) := by
  rw [gradientMoment_eq_rational, moment_gradient_one_zero, radialMomentNat_eq (by norm_num) ha]
  simp only [radialCellValue, Nat.reduceEqDiff, ↓reduceIte]

set_option exponentiation.threshold 1000 in
/-- The coefficient moment of entry `(0,1)` is `radialMomentNat 2` divided by
`44 * polarScale * 2^736`. The radial order is below three; the angular order is arbitrary. -/
theorem gradientMoment_zero_one_eq {a : ℕ} (ha : a < 3) (b : ℕ) :
    gradientMoment 0 1 a b =
      (radialMomentNat 2 a b : ℝ) / ((44 * polarScale * 2 ^ 736 : ℚ) : ℝ) := by
  rw [gradientMoment_eq_rational, moment_gradient_zero_one, radialMomentNat_eq (by norm_num) ha]
  simp only [radialCellValue, Nat.reduceEqDiff, ↓reduceIte]

set_option exponentiation.threshold 1000 in
/-- The coefficient moment of entry `(1,1)` is `radialMomentNat 3` divided by
`44 * polarScale * 2^736`. The radial order is below three; the angular order is arbitrary. -/
theorem gradientMoment_one_one_eq {a : ℕ} (ha : a < 3) (b : ℕ) :
    gradientMoment 1 1 a b =
      (radialMomentNat 3 a b : ℝ) / ((44 * polarScale * 2 ^ 736 : ℚ) : ℝ) := by
  rw [gradientMoment_eq_rational, moment_gradient_one_one, radialMomentNat_eq (by norm_num) ha]
  simp only [radialCellValue, Nat.reduceEqDiff, ↓reduceIte]

set_option exponentiation.threshold 1000 in
/-- The coefficient moment of entry `(2,2)` is `radialMomentNat 4` divided by
`44 * polarScale * 2^736`. The radial order is below three; the angular order is arbitrary. -/
theorem gradientMoment_two_two_eq {a : ℕ} (ha : a < 3) (b : ℕ) :
    gradientMoment 2 2 a b =
      (radialMomentNat 4 a b : ℝ) / ((44 * polarScale * 2 ^ 736 : ℚ) : ℝ) := by
  rw [gradientMoment_eq_rational, moment_gradient_two_two, radialMomentNat_eq (by norm_num) ha]
  simp only [radialCellValue, Nat.reduceEqDiff, ↓reduceIte]

set_option exponentiation.threshold 1000 in
/-- The coefficient moment of entry `(2,0)` is `swirlMomentNat 0 0` divided by
`88 * 2^136`. The radial order is below three; the angular order is arbitrary. -/
theorem gradientMoment_two_zero_eq {a : ℕ} (ha : a < 3) (b : ℕ) :
    gradientMoment 2 0 a b =
      (swirlMomentNat 0 0 a b : ℝ) / ((88 * 2 ^ 136 : ℚ) : ℝ) := by
  rw [gradientMoment_eq_rational, moment_gradient_two_zero, swirlMomentNat_eq (by norm_num) ha]
  simp only [swirlCellValue, ↓reduceIte, pow_zero, Nat.cast_one]

set_option exponentiation.threshold 1000 in
/-- The coefficient moment of entry `(0,2)` is `swirlMomentNat 0 1` divided by
`44 * 2^136`. The radial order is below three; the angular order is arbitrary. -/
theorem gradientMoment_zero_two_eq {a : ℕ} (ha : a < 3) (b : ℕ) :
    gradientMoment 0 2 a b =
      (swirlMomentNat 0 1 a b : ℝ) / ((44 * 2 ^ 136 : ℚ) : ℝ) := by
  rw [gradientMoment_eq_rational, moment_gradient_zero_two, swirlMomentNat_eq (by norm_num) ha]
  simp only [swirlCellValue, Nat.reduceEqDiff, ↓reduceIte, pow_zero, Nat.cast_one]

set_option exponentiation.threshold 1000 in
/-- The coefficient moment of entry `(2,1)` is `swirlMomentNat 1 1` divided by
`44 * 2^136`. The radial order is below three; the angular order is arbitrary. -/
theorem gradientMoment_two_one_eq {a : ℕ} (ha : a < 3) (b : ℕ) :
    gradientMoment 2 1 a b =
      (swirlMomentNat 1 1 a b : ℝ) / ((44 * 2 ^ 136 : ℚ) : ℝ) := by
  rw [gradientMoment_eq_rational, moment_gradient_two_one, swirlMomentNat_eq (by norm_num) ha]
  simp only [swirlCellValue, Nat.reduceEqDiff, ↓reduceIte, pow_one]

set_option exponentiation.threshold 1000 in
/-- The coefficient moment of entry `(1,2)` is `swirlMomentNat 0 2` divided by
`44 * 2^136`. The radial order is below three; the angular order is arbitrary. -/
theorem gradientMoment_one_two_eq {a : ℕ} (ha : a < 3) (b : ℕ) :
    gradientMoment 1 2 a b =
      (swirlMomentNat 0 2 a b : ℝ) / ((44 * 2 ^ 136 : ℚ) : ℝ) := by
  rw [gradientMoment_eq_rational, moment_gradient_one_two, swirlMomentNat_eq (by norm_num) ha]
  simp only [swirlCellValue, Nat.reduceEqDiff, ↓reduceIte, pow_zero, Nat.cast_one]

/-- The certified upper bounds of the moments of order `a + b ≤ 2`: the exact moments rounded up
to six significant digits. -/
def gradientMomentBound : Fin 3 → Fin 3 → ℕ → ℕ → ℚ
  | 0, 0, 0, 0 => 58599 / 5000
  | 0, 0, 1, 0 => 31138 / 125
  | 0, 0, 0, 1 => 18431 / 125
  | 0, 0, 2, 0 => 117933 / 10
  | 0, 0, 1, 1 => 259681 / 50
  | 0, 0, 0, 2 => 74711 / 20
  | 0, 1, 0, 0 => 237307 / 10000
  | 0, 1, 1, 0 => 294969 / 1000
  | 0, 1, 0, 1 => 207619 / 500
  | 0, 1, 2, 0 => 52797 / 5
  | 0, 1, 1, 1 => 747351 / 100
  | 0, 1, 0, 2 => 116779 / 10
  | 0, 2, 0, 0 => 121881 / 50000
  | 0, 2, 1, 0 => 44257 / 2500
  | 0, 2, 0, 1 => 101449 / 10000
  | 0, 2, 2, 0 => 378571 / 1000
  | 0, 2, 1, 1 => 220487 / 2500
  | 0, 2, 0, 2 => 151043 / 1000
  | 1, 0, 0, 0 => 39737 / 4000
  | 1, 0, 1, 0 => 316101 / 1000
  | 1, 0, 0, 1 => 29277 / 250
  | 1, 0, 2, 0 => 18821 / 1
  | 1, 0, 1, 1 => 142261 / 25
  | 1, 0, 0, 2 => 260287 / 100
  | 1, 1, 0, 0 => 62083 / 5000
  | 1, 1, 1, 0 => 60401 / 250
  | 1, 1, 0, 1 => 30913 / 200
  | 1, 1, 2, 0 => 57862 / 5
  | 1, 1, 1, 1 => 520757 / 100
  | 1, 1, 0, 2 => 385439 / 100
  | 1, 2, 0, 0 => 235819 / 100000
  | 1, 2, 1, 0 => 41663 / 2000
  | 1, 2, 0, 1 => 399369 / 100000
  | 1, 2, 2, 0 => 297383 / 500
  | 1, 2, 1, 1 => 39753 / 1000
  | 1, 2, 0, 2 => 236117 / 10000
  | 2, 0, 0, 0 => 103463 / 25000
  | 2, 0, 1, 0 => 559287 / 10000
  | 2, 0, 0, 1 => 37099 / 1250
  | 2, 0, 2, 0 => 98361 / 50
  | 2, 0, 1, 1 => 302381 / 500
  | 2, 0, 0, 2 => 144111 / 200
  | 2, 1, 0, 0 => 101449 / 10000
  | 2, 1, 1, 0 => 220487 / 2500
  | 2, 1, 0, 1 => 151043 / 1000
  | 2, 1, 2, 0 => 99419 / 50
  | 2, 1, 1, 1 => 40661 / 25
  | 2, 1, 0, 2 => 91293 / 20
  | 2, 2, 0, 0 => 11387 / 2500
  | 2, 2, 1, 0 => 172507 / 5000
  | 2, 2, 0, 1 => 224869 / 10000
  | 2, 2, 2, 0 => 202507 / 250
  | 2, 2, 1, 1 => 38187 / 125
  | 2, 2, 0, 2 => 206403 / 500
  | _, _, _, _ => 0

/-- A checked cross-multiplication in the naturals bounds a real quotient by an exact
rational upper bound when both denominators are positive. -/
theorem div_le_of_natCheck {M S qn qd : ℕ} (hS : 0 < S) (hqd : 0 < qd)
    (h : Nat.ble (qd * M) (qn * S) = true) : (M : ℝ) / S ≤ ((qn / qd : ℚ) : ℝ) := by
  have h' := Nat.le_of_ble_eq_true h
  push_cast
  rw [div_le_div_iff₀ (by exact_mod_cast hS) (by exact_mod_cast hqd)]
  exact_mod_cast (by rw [Nat.mul_comm M]; exact h' : M * qd ≤ qn * S)

/-- The nonnegative derivative orders with total order at most two are exactly the
six pairs `(0,0)`, `(1,0)`, `(0,1)`, `(2,0)`, `(1,1)` and `(0,2)`. -/
theorem orders_of_le_two {a b : ℕ} (hab : a + b ≤ 2) :
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨
      (a = 0 ∧ b = 2) := by
  omega

set_option exponentiation.threshold 1000 in
/-- For total derivative order at most two, the exact coefficient moment of entry
`(0,0)` is bounded by its stored six-digit rational bound. -/
theorem gradientMoment_zero_zero_le {a b : ℕ} (hab : a + b ≤ 2) :
    gradientMoment 0 0 a b ≤ gradientMomentBound 0 0 a b := by
  rw [gradientMoment_zero_zero_eq (by omega),
    show (((88 * 2 ^ 736 : ℚ)) : ℝ) = ((88 * 2 ^ 736 : ℕ) : ℝ) by push_cast; ring]
  rcases orders_of_le_two hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> simp only [gradientMomentBound] <;>
    exact div_le_of_natCheck (by positivity) (by norm_num) (by decide +kernel)

set_option exponentiation.threshold 1000 in
/-- For total derivative order at most two, the exact coefficient moment of entry
`(1,0)` is bounded by its stored six-digit rational bound. -/
theorem gradientMoment_one_zero_le {a b : ℕ} (hab : a + b ≤ 2) :
    gradientMoment 1 0 a b ≤ gradientMomentBound 1 0 a b := by
  rw [gradientMoment_one_zero_eq (by omega),
    show (((88 * polarScale * 2 ^ 736 : ℚ)) : ℝ) = ((88 * polarScale * 2 ^ 736 : ℕ) : ℝ) by
      push_cast; ring]
  rcases orders_of_le_two hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> simp only [gradientMomentBound] <;>
    exact div_le_of_natCheck
      (Nat.mul_pos (Nat.mul_pos (by norm_num) polarScale_pos) (pow_pos (by norm_num) _))
      (by norm_num) (by decide +kernel)

set_option exponentiation.threshold 1000 in
/-- For total derivative order at most two, the exact coefficient moment of entry
`(0,1)` is bounded by its stored six-digit rational bound. -/
theorem gradientMoment_zero_one_le {a b : ℕ} (hab : a + b ≤ 2) :
    gradientMoment 0 1 a b ≤ gradientMomentBound 0 1 a b := by
  rw [gradientMoment_zero_one_eq (by omega),
    show (((44 * polarScale * 2 ^ 736 : ℚ)) : ℝ) = ((44 * polarScale * 2 ^ 736 : ℕ) : ℝ) by
      push_cast; ring]
  rcases orders_of_le_two hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> simp only [gradientMomentBound] <;>
    exact div_le_of_natCheck
      (Nat.mul_pos (Nat.mul_pos (by norm_num) polarScale_pos) (pow_pos (by norm_num) _))
      (by norm_num) (by decide +kernel)

set_option exponentiation.threshold 1000 in
/-- For total derivative order at most two, the exact coefficient moment of entry
`(1,1)` is bounded by its stored six-digit rational bound. -/
theorem gradientMoment_one_one_le {a b : ℕ} (hab : a + b ≤ 2) :
    gradientMoment 1 1 a b ≤ gradientMomentBound 1 1 a b := by
  rw [gradientMoment_one_one_eq (by omega),
    show (((44 * polarScale * 2 ^ 736 : ℚ)) : ℝ) = ((44 * polarScale * 2 ^ 736 : ℕ) : ℝ) by
      push_cast; ring]
  rcases orders_of_le_two hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> simp only [gradientMomentBound] <;>
    exact div_le_of_natCheck
      (Nat.mul_pos (Nat.mul_pos (by norm_num) polarScale_pos) (pow_pos (by norm_num) _))
      (by norm_num) (by decide +kernel)

set_option exponentiation.threshold 1000 in
/-- For total derivative order at most two, the exact coefficient moment of entry
`(2,2)` is bounded by its stored six-digit rational bound. -/
theorem gradientMoment_two_two_le {a b : ℕ} (hab : a + b ≤ 2) :
    gradientMoment 2 2 a b ≤ gradientMomentBound 2 2 a b := by
  rw [gradientMoment_two_two_eq (by omega),
    show (((44 * polarScale * 2 ^ 736 : ℚ)) : ℝ) = ((44 * polarScale * 2 ^ 736 : ℕ) : ℝ) by
      push_cast; ring]
  rcases orders_of_le_two hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> simp only [gradientMomentBound] <;>
    exact div_le_of_natCheck
      (Nat.mul_pos (Nat.mul_pos (by norm_num) polarScale_pos) (pow_pos (by norm_num) _))
      (by norm_num) (by decide +kernel)

set_option exponentiation.threshold 1000 in
/-- For total derivative order at most two, the exact coefficient moment of entry
`(2,0)` is bounded by its stored six-digit rational bound. -/
theorem gradientMoment_two_zero_le {a b : ℕ} (hab : a + b ≤ 2) :
    gradientMoment 2 0 a b ≤ gradientMomentBound 2 0 a b := by
  rw [gradientMoment_two_zero_eq (by omega),
    show (((88 * 2 ^ 136 : ℚ)) : ℝ) = ((88 * 2 ^ 136 : ℕ) : ℝ) by push_cast; ring]
  rcases orders_of_le_two hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> simp only [gradientMomentBound] <;>
    exact div_le_of_natCheck (by positivity) (by norm_num) (by decide +kernel)

set_option exponentiation.threshold 1000 in
/-- For total derivative order at most two, the exact coefficient moment of entry
`(0,2)` is bounded by its stored six-digit rational bound. -/
theorem gradientMoment_zero_two_le {a b : ℕ} (hab : a + b ≤ 2) :
    gradientMoment 0 2 a b ≤ gradientMomentBound 0 2 a b := by
  rw [gradientMoment_zero_two_eq (by omega),
    show (((44 * 2 ^ 136 : ℚ)) : ℝ) = ((44 * 2 ^ 136 : ℕ) : ℝ) by push_cast; ring]
  rcases orders_of_le_two hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> simp only [gradientMomentBound] <;>
    exact div_le_of_natCheck (by positivity) (by norm_num) (by decide +kernel)

set_option exponentiation.threshold 1000 in
/-- For total derivative order at most two, the exact coefficient moment of entry
`(2,1)` is bounded by its stored six-digit rational bound. -/
theorem gradientMoment_two_one_le {a b : ℕ} (hab : a + b ≤ 2) :
    gradientMoment 2 1 a b ≤ gradientMomentBound 2 1 a b := by
  rw [gradientMoment_two_one_eq (by omega),
    show (((44 * 2 ^ 136 : ℚ)) : ℝ) = ((44 * 2 ^ 136 : ℕ) : ℝ) by push_cast; ring]
  rcases orders_of_le_two hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> simp only [gradientMomentBound] <;>
    exact div_le_of_natCheck (by positivity) (by norm_num) (by decide +kernel)

set_option exponentiation.threshold 1000 in
/-- For total derivative order at most two, the exact coefficient moment of entry
`(1,2)` is bounded by its stored six-digit rational bound. -/
theorem gradientMoment_one_two_le {a b : ℕ} (hab : a + b ≤ 2) :
    gradientMoment 1 2 a b ≤ gradientMomentBound 1 2 a b := by
  rw [gradientMoment_one_two_eq (by omega),
    show (((44 * 2 ^ 136 : ℚ)) : ℝ) = ((44 * 2 ^ 136 : ℕ) : ℝ) by push_cast; ring]
  rcases orders_of_le_two hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> simp only [gradientMomentBound] <;>
    exact div_le_of_natCheck (by positivity) (by norm_num) (by decide +kernel)

/-- The 54 coefficient moments of order `a + b ≤ 2` of the frozen gradient tables are at most the
six-digit bounds `gradientMomentBound`. -/
theorem gradientMoment_le (i j : Fin 3) {a b : ℕ} (hab : a + b ≤ 2) :
    gradientMoment i j a b ≤ gradientMomentBound i j a b := by
  fin_cases i <;> fin_cases j
  · exact gradientMoment_zero_zero_le hab
  · exact gradientMoment_zero_one_le hab
  · exact gradientMoment_zero_two_le hab
  · exact gradientMoment_one_zero_le hab
  · exact gradientMoment_one_one_le hab
  · exact gradientMoment_one_two_le hab
  · exact gradientMoment_two_zero_le hab
  · exact gradientMoment_two_one_le hab
  · exact gradientMoment_two_two_le hab

/-- Every mixed partial derivative of order at most two of every entry of the frozen gradient
table is bounded by the certified six-digit bound. -/
theorem abs_mixedDeriv_gradientTrig_le_bound (i j : Fin 3) (a b : ℕ) (hab : a + b ≤ 2)
    (β θ : ℝ) :
    |iteratedDeriv a (fun t ↦ iteratedDeriv b
        (fun u ↦ (frozenCandidate.gradientTrig i j).eval t u) θ) β| ≤
      gradientMomentBound i j a b :=
  (abs_mixedDeriv_gradientTrig_le i j a b β θ).trans (gradientMoment_le i j hab)

end NavierStokes.SpectralProfile
