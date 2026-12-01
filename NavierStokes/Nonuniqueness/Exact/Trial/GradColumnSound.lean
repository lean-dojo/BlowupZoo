/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.GradColumnPrograms
public import NavierStokes.Nonuniqueness.Exact.Trial.GradAngularWeights

/-!
# What the test of the stored columns of the gradient rows proves

## Motivation

The row Gram matrices of the gradient (`gradRowGramOf`) are bilinear forms of stored columns.
The bound of the gradient form needs to know what the stored columns are: which statement about
them is enough, and does the kernel test `gradColumnsCheckOf` give it?

## The idea

The bound needs three facts about the stored column `l'` of the matrix `m`: it is a row of `150`
slots of width `massWidth`; its signed slots are at most `2²¹⁶`, so that level 8's `massEntry`
reads the bilinear form; and slot `149 - l` is within half a unit of the Gram entry
`∑_{b < 613} Ω_b θ_l(b) θ'_{l'}(b)` over `2^s`, with `s = 94` and `s = 218` for the matrix `9`.
These are the fields of `GradColumnsSound`. So a stored slot is a nearest integer of the entry
over `2^s`. Nothing says which of the two neighbours is stored when the entry lies half way,
so the columns are not stated to be `angularGramColumn` (`Exact/Trial/GradRowPrograms.lean`).
Half a unit is all the bound uses.

The test `gradColumnsCheckOf` is SymLean's `weightedGramCheck`, and its statement
`weightedGramCheck_spec` gives the three facts when the products of two rewritten rows fit their
slots. The weights are at most `ω ≤ 2¹¹⁰` for the ten matrices with the sine weights and at most
`ω · 2¹²⁶` for the matrix `9`, because the cosine word is at most `2⁶³`; so `608` and `736` bits
are enough.

## Main results

* `GradColumnsSound Ω Θ G` (scope: all weights, all angular rows, all stored columns): the three
  facts, for the eleven matrices.
* `cosUpperWord_le` (all rules, all words, all nodes): the upper word of the cosine is at most
  `2⁶³`.
* `gradStoredWeight_eq` (all stored rows whose slots are the upper sine weights): the weights
  read from the stored row are `gradAngularWeight`.
* `gradColumnsSound_of_checks` (all words `lit` whose `613` upper sine weights are at most some
  `ω ≤ 2¹¹⁰`, all node weights equal to `gradAngularWeight 612 lit` at the nodes, all angular
  rows, all stored columns, all splittings of the `150` columns into ranges of equal length): if
  the tests of all ranges of the eleven matrices pass, the stored columns are sound.

## Relations

`weightedGramCheck_spec` (`Upstream/SymLean/Numerics/WeightedGramCheck.lean`);
`gradAngularWeight`, `gradMatrixShift`, `cosUpperWord` (`Exact/Trial/GradRowPrograms.lean`);
`gradAngularWeight_of_ne` (`Exact/Trial/GradAngularWeights.lean`).
The row form of the gradient at the nodes (`Exact/Trial/GradNodes.lean`) takes
`GradColumnsSound` as its hypothesis; the instance for the November data is
`November.trialGradColumnsSound` (`ExactCert/TrialGram/GradColumnChecks.lean`).

## What stays open

Nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset

/-- **The stored columns of the eleven angular Gram matrices are sound** for the angular rows
`Θ` and the node weights `Ω m`: each column `G m l'` is a row of `150` slots of width
`massWidth`, its signed slots are at most `2²¹⁶` in absolute value, and slot `149 - l` of the
column `l'` of the matrix `m` is within half a unit of the Gram entry
`∑_{b < 613} Ω m b · θ_l(b) · θ'_{l'}(b)` over `2^(gradMatrixShift m)`, for the signed slots of
width `233` of the rows of the two kinds of `m`. -/
structure GradColumnsSound (Ω : ℕ → ℕ → ℕ) (Θ : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ) : Prop where
  lt : ∀ m < 11, ∀ l' < 150, G m l' < 2 ^ (massWidth * 150)
  natAbs_le : ∀ m < 11, ∀ l < 150, ∀ l' < 150,
    (signedSlot massWidth (149 - l) (G m l')).natAbs ≤ 2 ^ 216
  abs_sub_le : ∀ m < 11, ∀ l < 150, ∀ l' < 150,
    |∑ b ∈ range 613, (Ω m b : ℤ) * (signedSlot 233 b (Θ (gradMatrixRowKind m) l) *
        signedSlot 233 b (Θ (gradMatrixColKind m) l')) -
      2 ^ gradMatrixShift m * signedSlot massWidth (149 - l) (G m l')| ≤
        2 ^ (gradMatrixShift m - 1)

/-- The rewritten rows of a matrix other than `9` have slots of `608` bits. -/
theorem gradColumnWidth_of_ne {m : ℕ} (hm : m ≠ 9) : gradColumnWidth m = 608 := by
  unfold gradColumnWidth
  cases h : Nat.beq m 9 with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true h) hm

/-- The entries of a stored matrix other than `9` are divided by `2⁹⁴`. -/
theorem gradMatrixShift_of_ne {m : ℕ} (hm : m ≠ 9) : gradMatrixShift m = 94 := by
  unfold gradMatrixShift
  cases h : Nat.beq m 9 with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true h) hm

/-- The upper word of the cosine is at most `2⁶³`, for every rule, all words and every node. -/
theorem cosUpperWord_le (P lit b : ℕ) : cosUpperWord P lit b ≤ 2 ^ 63 := by
  have h : cosWord P lit b < 2 ^ 64 := slot_lt 64 _ lit
  unfold cosUpperWord
  rw [Nat.add_eq, Nat.sub_eq]
  omega

/-- The weights of the matrix `9` are at most `ω · 2¹²⁶` when the upper sine weights are at
most `ω`. -/
theorem gradAngularWeight_nine_le {P lit ω b : ℕ}
    (hω : sinWeightUpper P 100 (cosWord P lit) b ≤ ω) :
    gradAngularWeight P lit 9 b ≤ ω * 2 ^ 126 := by
  unfold gradAngularWeight
  rw [show Nat.beq 9 9 = true from rfl, Bool.cond_true, Nat.mul_eq, Nat.pow_eq]
  calc sinWeightUpper P 100 (cosWord P lit) b * cosUpperWord P lit b ^ 2
      ≤ ω * (2 ^ 63) ^ 2 :=
        Nat.mul_le_mul hω (Nat.pow_le_pow_left (cosUpperWord_le P lit b) 2)
    _ = ω * 2 ^ 126 := by rw [← pow_mul]

set_option exponentiation.threshold 1000 in
/-- The products of two rewritten rows of a matrix other than `9` fit slots of `608` bits. -/
private theorem fit_608 {ω : ℕ} (hω : ω ≤ 2 ^ 110) :
    613 * (ω * 2 ^ 233) * 2 ^ 233 < 2 ^ 608 :=
  calc 613 * (ω * 2 ^ 233) * 2 ^ 233 ≤ 2 ^ 10 * (2 ^ 110 * 2 ^ 233) * 2 ^ 233 := by
        gcongr
        norm_num
    _ = 2 ^ 586 := by simp only [← pow_add, Nat.reduceAdd]
    _ < 2 ^ 608 := by norm_num

set_option exponentiation.threshold 1000 in
/-- The products of two rewritten rows of the matrix `9` fit slots of `736` bits. -/
private theorem fit_736 {ω : ℕ} (hω : ω ≤ 2 ^ 110) :
    613 * (ω * 2 ^ 126 * 2 ^ 233) * 2 ^ 233 < 2 ^ 736 :=
  calc 613 * (ω * 2 ^ 126 * 2 ^ 233) * 2 ^ 233
      ≤ 2 ^ 10 * (2 ^ 110 * 2 ^ 126 * 2 ^ 233) * 2 ^ 233 := by
        gcongr
        norm_num
    _ = 2 ^ 712 := by simp only [← pow_add, Nat.reduceAdd]
    _ < 2 ^ 736 := by norm_num

/-- The weights read from a stored row are the weights `gradAngularWeight` at the `613` nodes,
when the slots of the row are the upper sine weights. -/
theorem gradStoredWeight_eq {S lit : ℕ}
    (hS : ∀ b < 613, slot 128 b S = sinWeightUpper 612 100 (cosWord 612 lit) b) (m : ℕ) {b : ℕ}
    (hb : b < 613) : gradStoredWeight S lit m b = gradAngularWeight 612 lit m b := by
  unfold gradStoredWeight gradAngularWeight
  rw [hS b hb]

/-- **The stored columns are sound when the eleven tests pass.** For words `lit` of the rule
`612` whose upper sine weights at the `613` nodes are at most `ω ≤ 2¹¹⁰`, node weights `Ω` that
are `gradAngularWeight 612 lit` at the `613` nodes, all angular rows `Θ` and all stored columns
`G`: if the tests `gradColumnsCheckOf Ω Θ G m (S k) S` of `K` ranges of `S` columns,
`S K ≥ 150`, hold for the eleven matrices, then
`GradColumnsSound (gradAngularWeight 612 lit) Θ G`. A test is split into ranges because the
kernel keeps every rewritten row and every product until the end of one declaration. -/
theorem gradColumnsSound_of_checks {lit ω : ℕ} {Ω : ℕ → ℕ → ℕ} {Θ G : ℕ → ℕ → ℕ}
    (hω : ∀ b < 613, sinWeightUpper 612 100 (cosWord 612 lit) b ≤ ω) (hω' : ω ≤ 2 ^ 110)
    (hΩ : ∀ m < 11, ∀ b < 613, Ω m b = gradAngularWeight 612 lit m b)
    {S K : ℕ} (hS : 0 < S) (hK : 150 ≤ S * K)
    (h : ∀ m < 11, ∀ k < K, gradColumnsCheckOf Ω Θ G m (S * k) S = true) :
    GradColumnsSound (gradAngularWeight 612 lit) Θ G := by
  -- the three facts for one entry, from the statement of the test
  have key : ∀ m < 11, ∀ l < 150, ∀ l' < 150,
      G m l' < 2 ^ (massWidth * 150) ∧
      (signedSlot massWidth (149 - l) (G m l')).natAbs ≤ 2 ^ 216 ∧
      |∑ b ∈ range 613, (gradAngularWeight 612 lit m b : ℤ) *
          (signedSlot 233 b (Θ (gradMatrixRowKind m) l) *
            signedSlot 233 b (Θ (gradMatrixColKind m) l')) -
        2 ^ gradMatrixShift m * signedSlot massWidth (149 - l) (G m l')| ≤
          2 ^ (gradMatrixShift m - 1) := by
    intro m hm l hl l' hl'
    have hc := h m hm (l' / S) (Nat.div_lt_of_lt_mul (hl'.trans_le hK))
    have hlo : S * (l' / S) ≤ l' := Nat.mul_div_le l' S
    have hhi : l' < S * (l' / S) + S := by
      have := Nat.lt_mul_div_succ l' hS
      rwa [Nat.mul_add, Nat.mul_one] at this
    have hsum : ∑ b ∈ range 613, (gradAngularWeight 612 lit m b : ℤ) *
        (signedSlot 233 b (Θ (gradMatrixRowKind m) l) *
          signedSlot 233 b (Θ (gradMatrixColKind m) l')) =
        ∑ b ∈ range 613, (Ω m b : ℤ) * (signedSlot 233 b (Θ (gradMatrixRowKind m) l) *
          signedSlot 233 b (Θ (gradMatrixColKind m) l')) :=
      sum_congr rfl fun b hb ↦ by rw [hΩ m hm b (mem_range.mp hb)]
    rw [hsum]
    unfold gradColumnsCheckOf at hc
    by_cases h9 : m = 9
    · subst h9
      exact weightedGramCheck_spec (ω := ω * 2 ^ 126) (by decide) (by decide)
        (fun b hb ↦ (hΩ 9 hm b hb).le.trans (gradAngularWeight_nine_le (hω b hb)))
        (fit_736 hω') hc hl hlo hhi
    · have hs : gradMatrixShift m = 94 := gradMatrixShift_of_ne h9
      rw [gradColumnWidth_of_ne h9, hs] at hc
      rw [hs]
      exact weightedGramCheck_spec (ω := ω) (by norm_num) (by norm_num)
        (fun b hb ↦ (hΩ m hm b hb).le.trans ((gradAngularWeight_of_ne h9 b).le.trans (hω b hb)))
        (fit_608 hω') hc hl hlo hhi
  exact ⟨fun m hm l' hl' ↦ (key m hm 0 (by norm_num) l' hl').1,
    fun m hm l hl l' hl' ↦ (key m hm l hl l' hl').2.1,
    fun m hm l hl l' hl' ↦ (key m hm l hl l' hl').2.2⟩

end NavierStokes.Nonuniqueness.FiniteRank
