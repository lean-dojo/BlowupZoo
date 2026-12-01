/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.Assembly
import CAS.Numerics.PackedSignedRows

/-!
# The node weights of the assembly

For the reversed angular row `t` and the radial combination row `g` (`150` slots of `136` bits,
values below `2 ^ 64` holding a signed value plus `2 ^ 63`), `cNodeFast` is `2 ^ 140` plus the
rounded sum `∑ₙ Tₙ Gₙ / 2 ^ 60` of the signed values (`cNodeFast_eq`): slot `149` of the product
is `∑ₙ t (149 - n) g n`, and the residues of the rows modulo `2 ^ 136 - 1` are the sums of their
slots (`packSlots_mod`), which give the bias corrections.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

set_option exponentiation.threshold 600 in
/-- The node weight of the reversed angular row `tf` and the radial combination row `gf` is the
rounded sum `∑ₙ (tf (149 - n) - 2 ^ 63) (gf n - 2 ^ 63) / 2 ^ 60` plus `2 ^ 140`. -/
theorem cNodeFast_eq {tf gf : ℕ → ℕ} (htf : ∀ q, tf q < 2 ^ 64) (hgf : ∀ q, gf q < 2 ^ 64) :
    (cNodeFast (packSlots 136 150 tf) (cNodeConst (packSlots 136 150 tf)) (packSlots 136 150 gf)
        (cNodeBias (packSlots 136 150 gf)) : ℤ) =
      (∑ n ∈ range 150, ((tf (149 - n) : ℤ) - 2 ^ 63) * ((gf n : ℤ) - 2 ^ 63) + 2 ^ 59) / 2 ^ 60 +
        2 ^ 140 := by
  set P := ∑ n ∈ range 150, tf (149 - n) * gf n with hP
  set Ts := ∑ n ∈ range 150, tf n with hTs
  set Gs := ∑ n ∈ range 150, gf n with hGs
  have hTs' : ∑ n ∈ range 150, tf (149 - n) = Ts := sum_range_reflect tf 150
  have hTlt : Ts < 150 * 2 ^ 64 := by
    calc Ts ≤ ∑ n ∈ range 150, (2 ^ 64 - 1) := sum_le_sum fun n _ ↦ by have := htf n; omega
      _ < 150 * 2 ^ 64 := by simp
  have hGlt : Gs < 150 * 2 ^ 64 := by
    calc Gs ≤ ∑ n ∈ range 150, (2 ^ 64 - 1) := sum_le_sum fun n _ ↦ by have := hgf n; omega
      _ < 150 * 2 ^ 64 := by simp
  -- slot 149 of the product
  have hconv : ∀ q < 150 + 150, packedConvolution 150 150 tf gf q < 2 ^ 136 := by
    intro q _
    calc packedConvolution 150 150 tf gf q ≤ Ts * 2 ^ 64 :=
          packedConvolution_le _ _ _ _ _ (fun j ↦ (hgf j).le) q
      _ < 150 * 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hTlt (by positivity)
      _ ≤ 2 ^ 136 := by norm_num
  have hslot : slot 136 149 (Nat.mul (packSlots 136 150 tf) (packSlots 136 150 gf)) = P := by
    rw [Nat.mul_eq, slot_packSlots_mul hconv (by norm_num)]
    unfold packedConvolution
    rw [hP]
    rw [← sum_range_reflect (fun n ↦ tf (149 - n) * gf n) 150]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [sum_eq_single (149 - i)]
    · simp only [show i + (149 - i) = 149 by omega, ↓reduceIte,
        show 149 - (150 - 1 - i) = i by omega, show 150 - 1 - i = 149 - i by omega]
    · intro j _ hj
      simp only [show ¬ (i + j = 149) by omega, ↓reduceIte]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  have hm (a b : ℕ) : Nat.mod a b = a % b := rfl
  have hsr (a k : ℕ) : Nat.shiftRight a k = a / 2 ^ k := Nat.shiftRight_eq_div_pow a k
  have hmodT : packSlots 136 150 tf % (2 ^ 136 - 1) = Ts := by
    rw [packSlots_mod, Nat.mod_eq_of_lt (by omega)]
  have hmodG : packSlots 136 150 gf % (2 ^ 136 - 1) = Gs := by
    rw [packSlots_mod, Nat.mod_eq_of_lt (by omega)]
  unfold cNodeFast cNodeConst cNodeBias
  rw [hslot]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, hm, hsr, hmodT, hmodG, -Nat.reducePow]
  have hT63 : 2 ^ 63 * Ts ≤ 150 * 2 ^ 126 + 2 ^ 200 + 2 ^ 59 := by
    have : 2 ^ 63 * Ts < 2 ^ 63 * (150 * 2 ^ 64) :=
      Nat.mul_lt_mul_of_pos_left hTlt (by positivity)
    have : 2 ^ 63 * (150 * 2 ^ 64) ≤ 2 ^ 200 := by norm_num
    omega
  have hG63 : 2 ^ 63 * Gs ≤ P + (150 * 2 ^ 126 + 2 ^ 200 + 2 ^ 59 - 2 ^ 63 * Ts) := by
    have h1 : 2 ^ 63 * Gs < 2 ^ 63 * (150 * 2 ^ 64) :=
      Nat.mul_lt_mul_of_pos_left hGlt (by positivity)
    have h2 : 2 ^ 63 * Ts < 2 ^ 63 * (150 * 2 ^ 64) :=
      Nat.mul_lt_mul_of_pos_left hTlt (by positivity)
    have : 2 ^ 63 * (150 * 2 ^ 64) * 2 ≤ 2 ^ 200 := by norm_num
    omega
  rw [Int.natCast_ediv, Nat.cast_sub hG63, Nat.cast_add, Nat.cast_sub hT63]
  have hexp : ∑ n ∈ range 150, ((tf (149 - n) : ℤ) - 2 ^ 63) * ((gf n : ℤ) - 2 ^ 63) =
      (P : ℤ) - 2 ^ 63 * Gs - 2 ^ 63 * Ts + 150 * 2 ^ 126 := by
    have h1 : ∑ n ∈ range 150, ((tf (149 - n) : ℤ) - 2 ^ 63) * ((gf n : ℤ) - 2 ^ 63) =
        ∑ n ∈ range 150, (((tf (149 - n) * gf n : ℕ) : ℤ) - 2 ^ 63 * (gf n : ℤ) -
          2 ^ 63 * (tf (149 - n) : ℤ) + 2 ^ 63 * 2 ^ 63) :=
      sum_congr rfl fun n _ ↦ by push_cast; ring
    rw [h1, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const,
      card_range, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, hTs', ← hP, ← hGs]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hfin : ((P : ℤ) + (150 * 2 ^ 126 + 2 ^ 200 + 2 ^ 59 - 2 ^ 63 * Ts) - 2 ^ 63 * Gs) =
      (∑ n ∈ range 150, ((tf (149 - n) : ℤ) - 2 ^ 63) * ((gf n : ℤ) - 2 ^ 63) + 2 ^ 59) +
        2 ^ 140 * 2 ^ 60 := by
    rw [hexp]
    ring
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, -Nat.reducePow]
  rw [hfin, Int.add_mul_ediv_right _ _ (by positivity)]

end NavierStokes.Nonuniqueness.Ball
