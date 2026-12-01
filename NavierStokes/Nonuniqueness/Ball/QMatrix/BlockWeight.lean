/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.BlockEntry

/-!
# The node weight sum of a block certificate

Slots `1` and `2` of a nonzero block certificate hold `W = ∑ₖⱼ |cₖⱼ|`, the sum of the absolute
node weights read from the corners of the two accumulators (`blockCert_weight`), so that
`∑ₖⱼ |cₖⱼ| / 2 ^ 48 ≤ (slot 1 + 2 ^ 64 slot 2) / 2 ^ 48` (`sum_abs_weightReal_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- The weight sum stored in slots `1` and `2` of a block certificate. -/
def certWeight (cert : ℕ) : ℕ := slot 64 1 cert + 2 ^ 64 * slot 64 2 cert

/-- A nonzero block certificate stores its complete `blockWeightSum` in metadata slots one and two
of width 64; decoding those slots loses no high weight bits. -/
theorem blockCert_weight {S sA sB d : ℕ} {acc : ℕ × ℕ} (h : blockCert S sA sB d acc ≠ 0) :
    certWeight (blockCert S sA sB d acc) = blockWeightSum S sA sB acc := by
  unfold blockCert at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢ with hc
  swap
  · exact absurd rfl h
  unfold blockCheck at hc
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
  have hW := hc.1.1
  generalize blockWeightSum S sA sB acc = W at hW ⊢
  generalize Nat.land (roundRowByHalving 210 64 109 d (blockSums S sA sB acc))
    (slotMask (64 * (S * sB))) = M
  unfold certWeight
  simp only [Nat.add_eq, Nat.mul_eq, slot_eq]
  have e1 : (1 + 2 ^ 64 * W + 2 ^ 192 * M) / 2 ^ (64 * 1) = W + 2 ^ 128 * M := by
    rw [show 1 + 2 ^ 64 * W + 2 ^ 192 * M = 1 + 2 ^ 64 * (W + 2 ^ 128 * M) by ring]
    rw [show 64 * 1 = 64 by rfl, Nat.add_mul_div_left _ _ (by positivity)]
    simp
  have e2 : (1 + 2 ^ 64 * W + 2 ^ 192 * M) / 2 ^ (64 * 2) = W / 2 ^ 64 + 2 ^ 64 * M := by
    rw [show 64 * 2 = 128 by rfl,
      show 1 + 2 ^ 64 * W + 2 ^ 192 * M = (1 + 2 ^ 64 * W) + 2 ^ 128 * (2 ^ 64 * M) by ring,
      Nat.add_mul_div_left _ _ (by positivity)]
    congr 1
    rw [show 1 + 2 ^ 64 * W = 1 + 2 ^ 64 * (W % 2 ^ 64) + 2 ^ 128 * (W / 2 ^ 64) by
      have := Nat.mod_add_div W (2 ^ 64)
      rw [show (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num]
      nlinarith]
    rw [Nat.add_mul_div_left _ _ (by positivity)]
    have : 1 + 2 ^ 64 * (W % 2 ^ 64) < 2 ^ 128 := by
      have := Nat.mod_lt W (show 0 < 2 ^ 64 by positivity)
      have h128 : (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
      nlinarith
    rw [Nat.div_eq_of_lt this, zero_add]
  rw [e1, e2]
  have hW64 : W / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc W < 2 ^ 82 := hW
      _ ≤ 2 ^ 64 * 2 ^ 64 := by norm_num
  rw [show (2 : ℕ) ^ 128 * M = 2 ^ 64 * (2 ^ 64 * M) by ring, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hW64]
  have := Nat.mod_add_div W (2 ^ 64)
  omega

/-- **Weight sums.** For a nonzero block certificate the absolute node weights sum to at most the
stored weight over `2 ^ 48`. -/
theorem sum_abs_weightReal_le {S d : ℕ} {nodeRow : ℕ → ℕ → ℕ → ℕ} {G G' : ModeGroup}
    (hr : G.size + 1 < S) (hs : G'.size + 1 < S)
    (h : blockCert S G.size G'.size d (blockAccOf S nodeRow G G' (blockAngularRows G G')) ≠ 0) :
    ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind), |weightReal G G' k j| ≤
      (certWeight (blockCert S G.size G'.size d
        (blockAccOf S nodeRow G G' (blockAngularRows G G'))) : ℝ) / 2 ^ 48 := by
  rw [blockCert_weight h, blockAccOf_eq nodeRow G G' _ hr.le hs]
  set t := blockAngularRows G G'
  have hq : G.size + S * G'.size < S * (G'.size + 1) := by rw [Nat.mul_succ]; omega
  have h1 := le_shiftRight_packSlots (w := 210) (accPos S nodeRow G G' t) hq
  have h2 := le_shiftRight_packSlots (w := 210) (accNeg S nodeRow G G' t) hq
  rw [accPos_corner hr t] at h1
  rw [accNeg_corner hr t] at h2
  have hW : ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
      ((weightAt G G' t k j - 2 ^ 140) + (2 ^ 140 - weightAt G G' t k j)) ≤
      blockWeightSum S G.size G'.size (packSlots 210 (S * (G'.size + 1)) (accPos S nodeRow G G' t),
        packSlots 210 (S * (G'.size + 1)) (accNeg S nodeRow G G' t)) := by
    unfold blockWeightSum
    simp only [Nat.add_eq, sum_add_distrib]
    exact Nat.add_le_add h1 h2
  have hW' : ((∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
      ((weightAt G G' t k j - 2 ^ 140) + (2 ^ 140 - weightAt G G' t k j)) : ℕ) : ℝ) ≤
      (blockWeightSum S G.size G'.size (packSlots 210 (S * (G'.size + 1))
        (accPos S nodeRow G G' t), packSlots 210 (S * (G'.size + 1))
          (accNeg S nodeRow G G' t)) : ℝ) := by exact_mod_cast hW
  refine le_trans ?_ (div_le_div_of_nonneg_right hW' (by positivity))
  rw [Nat.cast_sum, sum_div]
  refine sum_le_sum fun k _ ↦ ?_
  rw [Nat.cast_sum, sum_div]
  refine sum_le_sum fun j _ ↦ le_of_eq ?_
  unfold weightReal
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
  congr 1
  rcases le_total (2 ^ 140) (weightAt G G' t k j) with hw | hw
  · rw [Nat.sub_eq_zero_of_le hw, add_zero, Nat.cast_sub hw, abs_of_nonneg (by
      have : ((2 ^ 140 : ℕ) : ℝ) ≤ (weightAt G G' t k j : ℝ) := by exact_mod_cast hw
      push_cast at this ⊢
      linarith)]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le hw, zero_add, Nat.cast_sub hw, abs_of_nonpos (by
      have : (weightAt G G' t k j : ℝ) ≤ ((2 ^ 140 : ℕ) : ℝ) := by exact_mod_cast hw
      push_cast at this ⊢
      linarith)]
    push_cast
    ring

end NavierStokes.Nonuniqueness.Ball
