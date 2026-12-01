/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.EnergyGram

/-!
# The moment row of the energy kernel

The moment row stores `⌊2^{r₀} / (d² - 1)⌋` at the slot `q - 1 + d` for even `d ≠ 0`
(`momentFormula`). With `ν̃_0 = 2^{r₀}` the kernel weights are then within `2^{-r₀}` of the moments
`1 / (1 - d²)` of the sine rule (`momentSpec_of_formula`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis CAS.Numerics Finset

/-- The negated moment `⌊2^{r₀} / (d² - 1)⌋` at the slot `r = q - 1 ± d`, `d` even and nonzero. -/
def momentFormula (r₀ q r : ℕ) : ℕ :=
  if r + 1 = q ∨ (r + 1 + q) % 2 = 1 then 0
  else 2 ^ r₀ / ((if r + 1 < q then q - 1 - r else r + 1 - q) ^ 2 - 1)

/-- The nonnegative off-center moment formula never exceeds its precision scale `2^r₀`, including
central, parity-zero and degenerate denominator branches. -/
theorem momentFormula_le (r₀ q r : ℕ) : momentFormula r₀ q r ≤ 2 ^ r₀ := by
  unfold momentFormula
  split_ifs <;> first | exact Nat.zero_le _ | exact Nat.div_le_self _ _

namespace EnergyKernel

variable {K : EnergyKernel} {L r₀ : ℕ}

/-- For a packed formula row and a precision below the slot width, every valid moment digit recovers
its exact formula value. -/
theorem momentValue_eq (hmom : K.moment = packSlots K.W (2 * K.q - 1) (momentFormula r₀ K.q))
    (hW : r₀ < K.W) {r : ℕ} (hr : r < 2 * K.q - 1) : K.momentValue r = momentFormula r₀ K.q r := by
  unfold momentValue
  rw [hmom, slot_packed_eq (fun k _ ↦ (momentFormula_le r₀ K.q k).trans_lt
    (Nat.pow_lt_pow_right (by norm_num) hW)), ite_eq_left hr]

/-- **The moments.** -/
theorem momentSpec_of_formula (hL : K.L = L)
    (hmom : K.moment = packSlots K.W (2 * K.q - 1) (momentFormula r₀ K.q)) (hW : r₀ < K.W)
    (hc0 : K.c0 = 2 ^ r₀) : K.MomentSpec L r₀ (1 / 2 ^ r₀) := by
  refine ⟨hc0, fun t ht s hs hts ↦ ?_⟩
  have hq : K.q = 4 * L + 1 := by unfold q; rw [hL]
  have hr : 2 * K.q - 2 - t - s < 2 * K.q - 1 := by omega
  unfold kernelWeight
  rw [momentValue_eq hmom hW hr, hc0]
  have hp : (0 : ℝ) < 2 ^ r₀ := by positivity
  by_cases h0 : s = K.q - 1 - t
  · have hf : momentFormula r₀ K.q (2 * K.q - 2 - t - s) = 0 := by
      unfold momentFormula; rw [ite_eq_left (Or.inl (by omega))]
    rw [ite_eq_left h0, hf]
    have hu : (((t + s : ℕ) : ℤ) - 2 * (2 * L)) = 0 := by omega
    rw [hu]
    simp [quarterSinLaurentMoment, hp.ne']
  · rw [ite_eq_right h0]
    -- the distance `d = |t + s - 2T|`, even and at least `2`
    set d := (if 2 * K.q - 2 - t - s + 1 < K.q then K.q - 1 - (2 * K.q - 2 - t - s)
      else 2 * K.q - 2 - t - s + 1 - K.q) with hd
    have hd2 : 2 ≤ d ∧ d % 2 = 0 ∧ ((((t + s : ℕ) : ℤ) - 2 * (2 * L)).natAbs = d) := by
      simp only [hd]; split_ifs <;> omega
    have hf : momentFormula r₀ K.q (2 * K.q - 2 - t - s) = 2 ^ r₀ / (d ^ 2 - 1) := by
      unfold momentFormula
      rw [ite_eq_right (by omega)]
    rw [hf]
    set D := d ^ 2 - 1 with hD
    have hD3 : 3 ≤ D := by
      have : 4 ≤ d ^ 2 := by nlinarith [hd2.1]
      omega
    have hDr : (D : ℝ) = (d : ℝ) ^ 2 - 1 := by
      rw [hD, Nat.cast_sub (by nlinarith [hd2.1]), Nat.cast_pow, Nat.cast_one]
    have hν : quarterSinLaurentMoment (((t + s : ℕ) : ℤ) - 2 * (2 * L)) = -1 / D := by
      unfold quarterSinLaurentMoment
      rw [hd2.2.2]
      have hk : ((d / 2 : ℕ) : ℝ) = (d : ℝ) / 2 := by
        rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero hd2.2.1) (by norm_num)]
        norm_num
      rw [hk, hDr]
      have h1 : (1 : ℝ) - 4 * ((d : ℝ) / 2) ^ 2 = -((d : ℝ) ^ 2 - 1) := by ring
      rw [h1, div_neg, neg_div]
    rw [hν]
    have hn1 := Nat.div_mul_le_self (2 ^ r₀) D
    have hn2 := Nat.lt_div_mul_add (a := 2 ^ r₀) (b := D) (by omega)
    have hDp : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have h1 : ((2 ^ r₀ / D : ℕ) : ℝ) * D ≤ 2 ^ r₀ := by exact_mod_cast hn1
    have h2 : (2 : ℝ) ^ r₀ < ((2 ^ r₀ / D : ℕ) : ℝ) * D + D := by exact_mod_cast hn2
    have key : (((0 : ℤ) - ((2 ^ r₀ / D : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ r₀ - -1 / D =
        (2 ^ r₀ - ((2 ^ r₀ / D : ℕ) : ℝ) * D) / (2 ^ r₀ * D) := by
      rw [Int.cast_sub, Int.cast_zero, Int.cast_natCast]
      field_simp
      ring
    rw [key, abs_div, abs_of_nonneg (by linarith), abs_of_pos (by positivity),
      div_le_div_iff₀ (by positivity) hp]
    nlinarith

end EnergyKernel

end NavierStokes.Nonuniqueness.Determinant
