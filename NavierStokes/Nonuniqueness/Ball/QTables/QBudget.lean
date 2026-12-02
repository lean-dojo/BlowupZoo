/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QTables.GRowSound
public import CAS.Numerics.Tactic
public import CAS.Numerics.MatrixPositivity
meta import CAS.Numerics.MatrixPositivity
public meta import NavierStokes.Nonuniqueness.Ball.QTables.GRowSound
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Coefficient budgets of the published compensation

For every stored entry `s` and radial mode `m` the sum `∑ₙ |qₘₙ|` of the absolute grid
numerators of the row is a natural number read from the packed grid rows (`qAbsSum`,
`qAbsSum_eq`). Two consequences enter the error of the certified Q matrices:

* `qAbsSum_total_le`: `∑ₘ ∑ₙ |qₘₙ| ≤ 12 · 2 ^ 128` for every entry;
* `remainderWeight_le`: with the rate `(2m + 2) π / 64` of mode `m` and any base rate
  `ρ ≤ 201 / 16`, `∑ₘ (∑ₙ |qₘₙ| / 2 ^ 128) (ρ + (2m + 2) π / 64) ^ 64 ≤ 6 · 10 ^ 98`, the sum
  behind the derivative of order `64` of the pairing integrands.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- Removing the bias gives the real absolute value represented by `biasedAbs`. -/
theorem cast_biasedAbs_real (b x : ℕ) : (biasedAbs b x : ℝ) = |(x : ℝ) - b| := by
  unfold biasedAbs
  rcases le_total b x with h | h
  · rw [Nat.add_eq, Nat.sub_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.add_zero,
      Nat.cast_sub h, abs_of_nonneg (by simp [h])]
  · rw [Nat.add_eq, Nat.sub_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.zero_add,
      Nat.cast_sub h, abs_of_nonpos (by simp [h])]
    ring

/-- The sum of the absolute signed slots `0, …, n - 1` of a row of width `w`. -/
def absSlotSum (w n row : ℕ) : ℕ := natSum n fun j ↦ biasedAbs (slotBias w) (slot w j row)

/-- The natural absolute-slot sum equals the sum of absolute real signed decodings. -/
theorem absSlotSum_eq (w n row : ℕ) :
    (absSlotSum w n row : ℝ) = ∑ j ∈ range n, |(signedSlot w j row : ℝ)| := by
  unfold absSlotSum
  rw [natSum_eq_sum]
  push_cast
  refine sum_congr rfl fun j _ ↦ ?_
  rw [cast_biasedAbs_real]
  unfold signedSlot
  push_cast
  rfl

/-- `∑ₙ |qₘₙ|` for the radial mode `m` of entry `s`, in grid units `2 ^ (-128)`. -/
def qAbsSum (s : Fin 6) (m : ℕ) : ℕ := absSlotSum (gridWidth s (m / 30)) 150 (gridRowNat s m)

/-- Each active compensation row budget is the sum of the magnitudes of its 150 integer
coefficients. -/
theorem qAbsSum_eq (s : Fin 6) {m : ℕ} (hm : m < 300) :
    (qAbsSum s m : ℝ) = ∑ n ∈ range 150, |(qNum s m n : ℝ)| := by
  unfold qAbsSum
  rw [absSlotSum_eq]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn' : n < 150 := mem_range.mp hn
  simp only [qNum, hm, hn', and_self, ↓reduceDIte]
  rw [compensationNumerator_eq_signedSlot]

/-- The weighted sum behind the remainder of the radial rule, in natural numbers. -/
def remainderWeightNat (s : Fin 6) : ℕ :=
  natSum 300 fun m ↦ qAbsSum s m * (502500 + 3927 * (m + 1)) ^ 64

/-- Every compensation entry satisfies the explicit order-64 radial remainder-weight bound at
numerator scale `2^128`. -/
theorem remainderWeightNat_le :
    ∀ s : Fin 6, remainderWeightNat s ≤ 6 * 10 ^ 98 * 2 ^ 128 * 40000 ^ 64 := by
  cega [fast, batch := 1]

/-- For each compensation entry, the total absolute coefficient budget over 300 radial rows is at
most `12 * 2^128`. -/
theorem qAbsSum_total_le : ∀ s : Fin 6, natSum 300 (qAbsSum s) ≤ 12 * 2 ^ 128 := by
  cega [fast, batch := 1]

/-- **Coefficient budget.** `∑ₘ ∑ₙ |qₘₙ| ≤ 12 · 2 ^ 128` for every stored entry. -/
theorem sum_abs_qNum_le (s : Fin 6) :
    ∑ m ∈ range 300, ∑ n ∈ range 150, |(qNum s m n : ℝ)| ≤ 12 * 2 ^ 128 := by
  have h := qAbsSum_total_le s
  rw [natSum_eq_sum] at h
  have h' : ((∑ m ∈ range 300, qAbsSum s m : ℕ) : ℝ) ≤ 12 * 2 ^ 128 := by exact_mod_cast h
  rw [Nat.cast_sum] at h'
  refine le_trans (le_of_eq ?_) h'
  exact sum_congr rfl fun m hm ↦ (qAbsSum_eq s (mem_range.mp hm)).symm

/-- **Remainder weight.** For a base rate `0 ≤ ρ ≤ 201 / 16`,
`∑ₘ (∑ₙ |qₘₙ| / 2 ^ 128) (ρ + (2m + 2) π / 64) ^ 64 ≤ 6 · 10 ^ 98`. -/
theorem remainderWeight_le (s : Fin 6) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 201 / 16) :
    ∑ m ∈ range 300, (∑ n ∈ range 150, |(qNum s m n : ℝ)| / 2 ^ 128) *
      (ρ + (2 * (m : ℝ) + 2) * Real.pi / 64) ^ 64 ≤ 6 * 10 ^ 98 := by
  have h := remainderWeightNat_le s
  unfold remainderWeightNat at h
  rw [natSum_eq_sum] at h
  have h' : ((∑ m ∈ range 300, qAbsSum s m * (502500 + 3927 * (m + 1)) ^ 64 : ℕ) : ℝ) ≤
      6 * 10 ^ 98 * 2 ^ 128 * 40000 ^ 64 := by exact_mod_cast h
  rw [Nat.cast_sum] at h'
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h'
  have hpi := Real.pi_lt_d4
  have hterm (m : ℕ) (hm : m < 300) :
      (∑ n ∈ range 150, |(qNum s m n : ℝ)| / 2 ^ 128) *
          (ρ + (2 * (m : ℝ) + 2) * Real.pi / 64) ^ 64 ≤
        (qAbsSum s m : ℝ) * (502500 + 3927 * ((m : ℝ) + 1)) ^ 64 / (2 ^ 128 * 40000 ^ 64) := by
    rw [← sum_div, ← qAbsSum_eq s hm]
    have hx0 : 0 ≤ ρ + (2 * (m : ℝ) + 2) * Real.pi / 64 := by positivity
    have hx : ρ + (2 * (m : ℝ) + 2) * Real.pi / 64 ≤ (502500 + 3927 * ((m : ℝ) + 1)) / 40000 := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1 : (2 * (m : ℝ) + 2) * Real.pi ≤ (2 * (m : ℝ) + 2) * (3927 / 1250) :=
        mul_le_mul_of_nonneg_left (by have := hpi; norm_num at this ⊢; linarith) (by positivity)
      have h2 : ρ ≤ 502500 / 40000 := by linarith
      calc ρ + (2 * (m : ℝ) + 2) * Real.pi / 64
          ≤ 502500 / 40000 + (2 * (m : ℝ) + 2) * (3927 / 1250) / 64 := by gcongr
        _ = (502500 + 3927 * ((m : ℝ) + 1)) / 40000 := by ring
    have hp := pow_le_pow_left₀ hx0 hx 64
    rw [div_pow] at hp
    have hq : (0 : ℝ) ≤ qAbsSum s m := Nat.cast_nonneg _
    calc (qAbsSum s m : ℝ) / 2 ^ 128 * (ρ + (2 * (m : ℝ) + 2) * Real.pi / 64) ^ 64
        ≤ (qAbsSum s m : ℝ) / 2 ^ 128 * ((502500 + 3927 * ((m : ℝ) + 1)) ^ 64 / 40000 ^ 64) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ m ∈ range 300,
        (qAbsSum s m : ℝ) * (502500 + 3927 * ((m : ℝ) + 1)) ^ 64 / (2 ^ 128 * 40000 ^ 64) :=
        sum_le_sum fun m hm ↦ hterm m (mem_range.mp hm)
    _ = (∑ m ∈ range 300, (qAbsSum s m : ℝ) * (502500 + 3927 * ((m : ℝ) + 1)) ^ 64) /
          (2 ^ 128 * 40000 ^ 64) := by rw [sum_div]
    _ ≤ 6 * 10 ^ 98 * 2 ^ 128 * 40000 ^ 64 / (2 ^ 128 * 40000 ^ 64) :=
        div_le_div_of_nonneg_right h' (by positivity)
    _ = 6 * 10 ^ 98 := by field_simp

end NavierStokes.Nonuniqueness.Ball
