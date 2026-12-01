/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.GradPrograms
public import NavierStokes.Nonuniqueness.Profile.ResidualWeights
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionTables

/-!
# The weights of the gradient rule in `θ`

## Motivation

The node sums of the gradient form of decaying fields have the sine weights of the rule with
`612` panels in `θ`, and one of the nine entries of the frame matrix of the derivative carries
the factor `cos θ`. The row programs of the gradient (`Exact/Trial/GradRowPrograms.lean`) use
integer weights `gradAngularWeight` for their eleven stored matrices. Are these integers above
the weights of the rule?

## The idea

For ten of the eleven matrices the integer weight is SymLean's upper sine weight, which level 8
proves to be above the sine weight on the scale `612 · 2¹⁰⁰`. For the matrix `9` it is
multiplied by the square of the word of the cosine plus one. The word is within one of
`2⁶² cos θ_b`, and the cosine is not negative in the first quarter. So the subtraction of the
bias `2⁶³` does not truncate, and the word plus one over `2⁶²` is above the cosine.

## Main results

* `gradAngularWeight_of_ne`, `gradAngularWeight_nine` (scope: all rules, all words, all nodes):
  the two cases of the weight.
* `quarterSinWeight_le_gradAngularWeight` (one example, the rule `612` with level 8's words;
  all nodes, all matrices but `9`): the sine weight is at most the integer weight over
  `612 · 2¹⁰⁰`.
* `cos_le_cosUpperWord` (all rules `P > 0`, all sound words, all nodes `b ≤ P`): the cosine at
  a node is not negative and at most `cosUpperWord / 2⁶²`.
* `quarterSinWeight_mul_cos_sq_le_gradAngularWeight` (one example, the rule `612` with level
  8's words; all nodes `b ≤ 612`): the sine weight times `cos² θ_b` is at most the integer
  weight of the matrix `9` over `612 · 2¹⁰⁰ · 2¹²⁴`.

## Relations

`gradAngularWeight` and `cosUpperWord` are those of `Exact/Trial/GradRowPrograms.lean`. Level
8: `quarterSinWeight_le_sinWeightUpper_thetaCosWord` (`Profile/ResidualWeights.lean`),
`WordsSound` (`Profile/FiniteRank/FactorNodes.lean`), `wordsSound_trigTableLiteral612`
(`Profile/FiniteRank/InteractionTables.lean`). The sums of the integer weights are in
`ExactCert/TrialGram/GradWeightSums.lean`, the row weights in `β` in
`Exact/Trial/GradWeights.lean`. `gradAngularWeight_of_ne` and the two inequalities of the rule
`612` are the three hypotheses on the weights in `θ` of the row form at the nodes,
`sum_weight_mul_sum_sq_gradEntryOf_le` (`Exact/Trial/GradNodes.lean`);
`sum_quarterSinWeight_mul_sum_sq_gradNodeV_le` (`Exact/Trial/GradFinal.lean`) applies it with
them. `Exact/Trial/GradColumnSound.lean` uses `gradAngularWeight_of_ne` for the size of the
weights.

## What stays open

Nothing. The row form of the gradient at the nodes is `sum_weight_mul_sum_sq_gradEntryOf_le`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics CAS.Analysis
open NavierStokes.SpectralProfile

/-- For a stored matrix other than `9` the weight of a node is the upper sine weight. -/
theorem gradAngularWeight_of_ne {P lit m : ℕ} (hm : m ≠ 9) (b : ℕ) :
    gradAngularWeight P lit m b = sinWeightUpper P 100 (cosWord P lit) b := by
  unfold gradAngularWeight
  cases h : Nat.beq m 9 with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true h) hm

/-- The sine weights of the rule `612` are at most the integer weights of the stored matrices
other than `9`, on the scale `612 · 2¹⁰⁰`. -/
theorem quarterSinWeight_le_gradAngularWeight {m : ℕ} (hm : m ≠ 9) (b : ℕ) :
    quarterSinWeight 612 b ≤
      (gradAngularWeight 612 trigTableLiteral612 m b : ℝ) / (612 * 2 ^ 100) := by
  rw [gradAngularWeight_of_ne hm]
  exact quarterSinWeight_le_sinWeightUpper_thetaCosWord b

/-- For the stored matrix `9` the weight of a node is the upper sine weight times the square of
the upper word of the cosine. -/
theorem gradAngularWeight_nine (P lit b : ℕ) :
    gradAngularWeight P lit 9 b =
      sinWeightUpper P 100 (cosWord P lit) b * cosUpperWord P lit b ^ 2 := by
  unfold gradAngularWeight
  rw [show Nat.beq 9 9 = true from rfl, Bool.cond_true, Nat.mul_eq, Nat.pow_eq]

/-- The cosine at a node of the first quarter is at most the upper word over `2⁶²`. -/
theorem cos_le_cosUpperWord {P lit : ℕ} (hP : 0 < P) (hlit : WordsSound P lit) {b : ℕ}
    (hb : b ≤ P) :
    Real.cos (b * Real.pi / (2 * P)) ≤ (cosUpperWord P lit b : ℝ) / 2 ^ 62 ∧
      0 ≤ Real.cos (b * Real.pi / (2 * P)) := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hc0 : 0 ≤ Real.cos (b * Real.pi / (2 * P)) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ b * Real.pi / (2 * P) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hbr : (b : ℝ) ≤ P := by exact_mod_cast hb
      nlinarith [Real.pi_pos]
  have hs := (hlit b (by omega)).1
  have hslot : cosWord P lit b = slot 64 (2 * b) lit := by
    unfold cosWord
    rw [Nat.mod_eq_of_lt (by omega)]
  have hsigned : (signedSlot 64 (2 * b) lit : ℝ) = (slot 64 (2 * b) lit : ℝ) - 2 ^ 63 := by
    rw [signedSlot, slotBias_succ]
    push_cast
    ring
  rw [hsigned] at hs
  have hup : 2 ^ 62 * Real.cos (b * Real.pi / (2 * P)) ≤
      (slot 64 (2 * b) lit : ℝ) + 1 - 2 ^ 63 := by
    linarith [(abs_le.mp hs).1]
  have hnat : 2 ^ 63 ≤ slot 64 (2 * b) lit + 1 := by
    have h : (2 : ℝ) ^ 63 ≤ (slot 64 (2 * b) lit : ℝ) + 1 := by nlinarith
    exact_mod_cast h
  have hcu : (cosUpperWord P lit b : ℝ) = (slot 64 (2 * b) lit : ℝ) + 1 - 2 ^ 63 := by
    unfold cosUpperWord
    rw [hslot, Nat.add_eq, Nat.sub_eq, Nat.cast_sub hnat]
    push_cast
    ring
  refine ⟨?_, hc0⟩
  rw [le_div_iff₀ (by positivity), hcu]
  linarith

/-- The weights of the stored matrix `9` are above the sine weights times `cos² θ`, on the scale
`612 · 2¹⁰⁰ · 2¹²⁴`. -/
theorem quarterSinWeight_mul_cos_sq_le_gradAngularWeight {b : ℕ} (hb : b ≤ 612) :
    quarterSinWeight 612 b * Real.cos (b * Real.pi / (2 * (612 : ℕ))) ^ 2 ≤
      (gradAngularWeight 612 trigTableLiteral612 9 b : ℝ) / (612 * 2 ^ 100 * 2 ^ 124) := by
  obtain ⟨hcos, hc0⟩ := cos_le_cosUpperWord (by norm_num) wordsSound_trigTableLiteral612 hb
  have hw : quarterSinWeight 612 b ≤
      (sinWeightUpper 612 100 (cosWord 612 trigTableLiteral612) b : ℝ) / (612 * 2 ^ 100) :=
    quarterSinWeight_le_sinWeightUpper_thetaCosWord b
  have hq0 : 0 ≤ quarterSinWeight 612 b := (quarterSinWeight_pos (by norm_num) b).le
  have hcos2 : Real.cos (b * Real.pi / (2 * (612 : ℕ))) ^ 2 ≤
      (cosUpperWord 612 trigTableLiteral612 b : ℝ) ^ 2 / 2 ^ 124 := by
    have h := pow_le_pow_left₀ hc0 hcos 2
    rwa [div_pow, ← pow_mul] at h
  have hgw : (gradAngularWeight 612 trigTableLiteral612 9 b : ℝ) =
      (sinWeightUpper 612 100 (cosWord 612 trigTableLiteral612) b : ℝ) *
        (cosUpperWord 612 trigTableLiteral612 b : ℝ) ^ 2 := by
    rw [gradAngularWeight_nine]
    push_cast
    ring
  calc quarterSinWeight 612 b * Real.cos (b * Real.pi / (2 * (612 : ℕ))) ^ 2
      ≤ (sinWeightUpper 612 100 (cosWord 612 trigTableLiteral612) b : ℝ) / (612 * 2 ^ 100) *
          ((cosUpperWord 612 trigTableLiteral612 b : ℝ) ^ 2 / 2 ^ 124) :=
        mul_le_mul hw hcos2 (sq_nonneg _) (hq0.trans hw)
    _ = (gradAngularWeight 612 trigTableLiteral612 9 b : ℝ) / (612 * 2 ^ 100 * 2 ^ 124) := by
        rw [hgw]
        ring

end NavierStokes.Nonuniqueness.FiniteRank
