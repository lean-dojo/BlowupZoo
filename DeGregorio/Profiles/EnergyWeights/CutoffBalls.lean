/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.EnergyWeights.Definitions
public import CAS.Numerics.GridBall

/-!
# Balls of the cutoff exponent at mesh points

At `x = m / 800` with `3200 < m < 4800` the logistic exponent
`cutoffExponent x = 1 / (x - 4) + 1 / (x - 6)` is the fraction
`800 (8000 - 2 m) / ((m - 3200) (4800 - m))`, negative for `m > 4000`; its sign, numerator and
denominator are natural-number expressions in `m` (`cutoffExponent_mesh`), and
`cutoffExponentBall P m` is its ball at precision `P` (`cutoffExponentBall_encloses`).
-/

@[expose] public section

namespace DeGregorio.Profiles

open CAS.Numerics

/-- The sign of the cutoff exponent at `m / 800`: negative past the midpoint `5`. -/
def cutoffExponentNeg (m : ℕ) : Bool := Nat.blt 4000 m

/-- The numerator `800 |8000 - 2 m|` of the cutoff exponent at `m / 800`. -/
def cutoffExponentNum (m : ℕ) : ℕ := 800 * ((8000 - 2 * m) + (2 * m - 8000))

/-- The denominator `(m - 3200) (4800 - m)` of the cutoff exponent at `m / 800`. -/
def cutoffExponentDen (m : ℕ) : ℕ := (m - 3200) * (4800 - m)

/-- The cutoff exponent at a mesh point of the transition as a signed fraction. -/
theorem cutoffExponent_mesh {m : ℕ} (h₁ : 3200 < m) (h₂ : m < 4800) :
    cutoffExponent ((m : ℚ) / 800) =
      signedFrac (cutoffExponentNeg m) (cutoffExponentNum m) (cutoffExponentDen m) := by
  have hm₁ : (3200 : ℚ) < m := by exact_mod_cast h₁
  have hm₂ : (m : ℚ) < 4800 := by exact_mod_cast h₂
  have e₄ : (m : ℚ) / 800 - 4 = ((m : ℚ) - 3200) / 800 := by ring
  have e₆ : (m : ℚ) / 800 - 6 = -((4800 - (m : ℚ)) / 800) := by ring
  have hden : ((cutoffExponentDen m : ℕ) : ℚ) = ((m : ℚ) - 3200) * (4800 - m) := by
    unfold cutoffExponentDen
    rw [Nat.cast_mul, Nat.cast_sub h₁.le, Nat.cast_sub h₂.le]
    norm_num
  have ha : (m : ℚ) - 3200 ≠ 0 := by linarith
  have hb : (4800 : ℚ) - m ≠ 0 := by linarith
  unfold cutoffExponent cutoffExponentNeg cutoffExponentNum
  rw [e₄, e₆]
  rcases Nat.lt_or_ge 4000 m with h | h
  · have hs : Nat.blt 4000 m = true := Nat.blt_eq.mpr h
    have hnum : ((800 * ((8000 - 2 * m) + (2 * m - 8000)) : ℕ) : ℚ) = 800 * (2 * m - 8000) := by
      rw [show 8000 - 2 * m = 0 by omega, Nat.zero_add, Nat.cast_mul,
        Nat.cast_sub (by omega : 8000 ≤ 2 * m)]
      push_cast
      ring
    rw [hs, signedFrac_true, hnum, hden]
    field_simp
    ring
  · have hs : Nat.blt 4000 m = false := by
      rw [Bool.eq_false_iff]; intro h'; exact absurd (Nat.blt_eq.mp h') (by omega)
    have hnum : ((800 * ((8000 - 2 * m) + (2 * m - 8000)) : ℕ) : ℚ) = 800 * (8000 - 2 * m) := by
      rw [show 2 * m - 8000 = 0 by omega, Nat.add_zero, Nat.cast_mul,
        Nat.cast_sub (by omega : 2 * m ≤ 8000)]
      push_cast
      ring
    rw [hs, signedFrac_false, hnum, hden]
    field_simp
    ring

/-- The ball of the cutoff exponent at the mesh point `m / 800`, at precision `P`. -/
def cutoffExponentBall (P m : ℕ) : GridBall :=
  GridBall.ofFrac P (cutoffExponentNeg m) (cutoffExponentNum m) (cutoffExponentDen m)

/-- For `3200 < m < 4800`, `cutoffExponentBall P m` encloses `cutoffExponent (m / 800)`. -/
theorem cutoffExponentBall_encloses (P : ℕ) {m : ℕ} (h₁ : 3200 < m) (h₂ : m < 4800) :
    (cutoffExponentBall P m).Encloses P (cutoffExponent ((m : ℚ) / 800)) := by
  rw [cutoffExponent_mesh h₁ h₂]
  exact GridBall.ofFrac_encloses_signedFrac P _ _ _

end DeGregorio.Profiles
