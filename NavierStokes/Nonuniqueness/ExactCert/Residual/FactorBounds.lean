/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Tables
public import NavierStokes.Nonuniqueness.Profile.ResidualFactorBounds

/-!
# The error of a factor row for sound tables

## Motivation

The residual program evaluates each factor at a node `β_j` by a packed sum in three stages
(`CAS.Numerics.factorRow`): data rows against `β` coefficients, then conversion rows, then node
rows. The second stage divides by `2^e` and rounds down. How far is slot `n` of the result from
the value it stands for, when the tables have `L` angular modes and `P` panels?

## The idea

SymLean's `abs_sub_factorRow_le` bounds the error of one factor row by the sum
`Σ_k |c_k| |G_k n| / 2^244` of its third stage, for all sizes, as long as the three stages fit
their slots. For sound tables the fits are the width facts of `ThetaTables.Sound`, and the sizes
of the conversion numerators, the quotient numerators, the swirl weights and the identity are
`2^(4L+1)`, `T.qb`, `2` and `1`. The first stage fits because the sum of the `β` coefficients is
below `2^98` and a data slot is at most `2^125`. The error sum is then at most `T.rowErr`
(`thirdStageSum_le`). There is one statement for each of the four conversion tables.

## Main results

All for every `L`, every `P`, sound tables `T`, every number `M'` of data rows and every node
`n ≤ P` (scope: all).

* `ThetaTables.Sound.abs_sub_factorRow_conv_le`: the conversion rows, `L + 1` slots.
* `ThetaTables.Sound.abs_sub_factorRow_quot_le`: the quotient rows, `L` slots.
* `ThetaTables.Sound.abs_sub_factorRow_swirl_le`: the swirl rows, `L` slots.
* `ThetaTables.Sound.abs_sub_factorRow_ident_le`: the identity rows, `L` slots.

## Relations

These are the general forms of `NavierStokes.SpectralProfile.abs_sub_factorRow_conv_le`,
`abs_sub_factorRow_qcn_le`, `abs_sub_factorRow_swq_le` and `abs_sub_factorRow_id_le`, which are
the case `L = 150`, `P = 612` with the bound `2^-156`. They use
`CAS.Numerics.abs_sub_factorRow_le` directly, where level 8 uses its instance
`abs_sub_signedSlot_factorRow_le` for 150 data slots and 613 node slots. The bound of the
conversion numerators is level 8's `conversionNumerator_le`. `Residual.Program` applies one of
the four to each of the 26 factors.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile

variable {L P : ℕ} {T : ThetaTables L P}

/-- The first stage fits its 224-bit slots when the sum of the coefficient bounds is below
`2^98` and a data slot is at most `2^125`. -/
private theorem firstStage_lt {M' Rb : ℕ} (hRb : M' * Rb < 2 ^ 98) :
    2 * M' * Rb * 2 ^ 125 < 2 ^ 224 := by
  calc 2 * M' * Rb * 2 ^ 125 = M' * Rb * 2 ^ 126 := by ring
    _ < 2 ^ 98 * 2 ^ 126 := Nat.mul_lt_mul_of_pos_right hRb (by positivity)
    _ = 2 ^ 224 := by norm_num

/-- The second stage fits slots of width `w` when it does for the first-stage bound
`2^98 2^125`. -/
private theorem secondStage_lt {L M' Rb Kb w : ℕ} (hRb : M' * Rb < 2 ^ 98)
    (h : 2 * L * (2 ^ 98 * 2 ^ 125) * Kb < 2 ^ w) :
    2 * L * (M' * Rb * 2 ^ 125) * Kb < 2 ^ w :=
  (Nat.mul_le_mul_right Kb (Nat.mul_le_mul_left (2 * L)
    (Nat.mul_le_mul_right (2 ^ 125) hRb.le))).trans_lt h

/-- For sound tables, the node slots `n ≤ P` of the rows `G (g k)`, where `G` is the cosine or
the sine table and `g k < 2 L + 2`, are at most `2^63` in absolute value. -/
private theorem ThetaTables.Sound.natAbs_node_le (hT : T.Sound) {G g : ℕ → ℕ}
    (hG : G = T.cos ∨ G = T.sin) {q₂ : ℕ} (hg : ∀ k < q₂, g k < 2 * L + 2) :
    ∀ n < P + 1, ∀ k < q₂, (signedSlot 352 n (G (g k))).natAbs ≤ 2 ^ 63 := by
  intro n hn k hk
  rcases hG with rfl | rfl
  · exact hT.natAbs_cos_le (hg k hk) hn
  · exact hT.natAbs_sin_le (hg k hk) hn

/-- For sound tables, the rows `G (g k)`, where `G` is the cosine or the sine table and
`g k < 2 L + 2`, fit their `P + 1` slots of 352 bits. -/
private theorem ThetaTables.Sound.node_lt (hT : T.Sound) {G g : ℕ → ℕ}
    (hG : G = T.cos ∨ G = T.sin) {q₂ : ℕ} (hg : ∀ k < q₂, g k < 2 * L + 2) :
    ∀ k < q₂, G (g k) < 2 ^ (352 * (P + 1)) := by
  intro k hk
  rcases hG with rfl | rfl
  · exact hT.cos_lt _ (hg k hk)
  · exact hT.sin_lt _ (hg k hk)

/-- **The error of a factor row with the conversion rows**, for sound tables with `L` modes and
`P` panels: if `approx` is the triple sum of the data slots over `2^120`, the `β` coefficients
over `2^62`, the conversion slots over `2^(4L)`, the integer factors and the node slots over
`2^62`, then slot `n ≤ P` of the factor row over `2^244` is within `T.rowErr` of `approx`. -/
theorem ThetaTables.Sound.abs_sub_factorRow_conv_le (hT : T.Sound) {M' α₁ Rb : ℕ}
    {R D cp cn g G : ℕ → ℕ} (hG : G = T.cos ∨ G = T.sin) (hg : ∀ k < L + 1, g k < 2 * L + 2)
    (approx : ℝ) {n : ℕ} (hn : n < P + 1)
    (happrox : approx = ∑ m ∈ range M', ∑ l ∈ range L,
      (signedSlot 224 l (D m) : ℝ) / 2 ^ 120 * ((((R m : ℤ) - α₁ : ℤ) : ℝ) / 2 ^ 62) *
        ∑ k ∈ range (L + 1), (signedSlot T.wc k (T.conv l) : ℝ) / 2 ^ (4 * L) *
          (((cp k : ℤ) - cn k : ℤ) : ℝ) *
            ((signedSlot 352 n (G (g k)) : ℝ) / 2 ^ 62))
    (hDrow : ∀ m < M', D m < 2 ^ (224 * L))
    (hD : ∀ m < M', ∀ l < L, (signedSlot 224 l (D m)).natAbs ≤ 2 ^ 125)
    (hR : ∀ m < M', ((R m : ℤ) - α₁).natAbs ≤ Rb) (hRb : M' * Rb < 2 ^ 98)
    (hc : ∀ k < L + 1, ((cp k : ℤ) - cn k).natAbs ≤ T.cb) :
    |approx - (signedSlot 352 n (factorRow 224 L M' α₁ R D T.wc (L + 1) T.conv
        (4 * L) 352 (P + 1) T.bias cp cn fun k ↦ G (g k)) : ℝ) / 2 ^ 244| ≤ T.rowErr :=
  (abs_sub_factorRow_le (s₁ := 120) (s₂ := 62) (s₃ := 62) (Db := 2 ^ 125)
    (Kb := 2 ^ (4 * L + 1)) (cb := T.cb) (Gb := 2 ^ 63) approx hn happrox hDrow hT.conv_lt
    (hT.node_lt hG hg) hD hR
    (fun l hl k hk ↦ by
      rw [hT.conv_slot l hl k hk]
      exact (Int.natAbs_natCast _).le.trans (conversionNumerator_le hl k))
    hc (hT.natAbs_node_le hG hg) hT.shift_conv (firstStage_lt hRb)
    (secondStage_lt hRb hT.fit_conv) hT.node_conv hT.bias_conv).trans
    (thirdStageSum_le (le_refl _) hc (hT.natAbs_node_le hG hg n hn))

/-- **The error of a factor row with the quotient rows**, for sound tables with `L` modes and
`P` panels: if `approx` is the triple sum of the data slots over `2^120`, the `β` coefficients
over `2^62`, the quotient slots over `2^(4L)`, the integer factors and the node slots over
`2^62`, then slot `n ≤ P` of the factor row over `2^244` is within `T.rowErr` of `approx`. -/
theorem ThetaTables.Sound.abs_sub_factorRow_quot_le (hT : T.Sound) {M' α₁ Rb : ℕ}
    {R D cp cn g G : ℕ → ℕ} (hG : G = T.cos ∨ G = T.sin) (hg : ∀ k < L, g k < 2 * L + 2)
    (approx : ℝ) {n : ℕ} (hn : n < P + 1)
    (happrox : approx = ∑ m ∈ range M', ∑ l ∈ range L,
      (signedSlot 224 l (D m) : ℝ) / 2 ^ 120 * ((((R m : ℤ) - α₁ : ℤ) : ℝ) / 2 ^ 62) *
        ∑ k ∈ range L, (signedSlot T.wq k (T.quot l) : ℝ) / 2 ^ (4 * L) *
          (((cp k : ℤ) - cn k : ℤ) : ℝ) *
            ((signedSlot 352 n (G (g k)) : ℝ) / 2 ^ 62))
    (hDrow : ∀ m < M', D m < 2 ^ (224 * L))
    (hD : ∀ m < M', ∀ l < L, (signedSlot 224 l (D m)).natAbs ≤ 2 ^ 125)
    (hR : ∀ m < M', ((R m : ℤ) - α₁).natAbs ≤ Rb) (hRb : M' * Rb < 2 ^ 98)
    (hc : ∀ k < L, ((cp k : ℤ) - cn k).natAbs ≤ T.cb) :
    |approx - (signedSlot 352 n (factorRow 224 L M' α₁ R D T.wq L T.quot
        (4 * L) 352 (P + 1) T.bias cp cn fun k ↦ G (g k)) : ℝ) / 2 ^ 244| ≤ T.rowErr :=
  (abs_sub_factorRow_le (s₁ := 120) (s₂ := 62) (s₃ := 62) (Db := 2 ^ 125)
    (Kb := T.qb) (cb := T.cb) (Gb := 2 ^ 63) approx hn happrox hDrow hT.quot_lt
    (hT.node_lt hG hg) hD hR
    (fun l hl k hk ↦ by
      rw [hT.quot_slot l hl k hk, Int.natAbs_natCast]
      exact hT.quot_le l hl k hk)
    hc (hT.natAbs_node_le hG hg) hT.shift_quot (firstStage_lt hRb)
    (secondStage_lt hRb hT.fit_quot) hT.node_quot hT.bias_quot).trans
    (thirdStageSum_le (Nat.le_succ L) hc (hT.natAbs_node_le hG hg n hn))

/-- **The error of a factor row with the swirl rows**, for sound tables with `L` modes and `P`
panels: if `approx` is the triple sum of the data slots over `2^120`, the `β` coefficients over
`2^62`, the swirl weights, the integer factors and the node slots over `2^62`, then slot
`n ≤ P` of the factor row over `2^244` is within `T.rowErr` of `approx`. -/
theorem ThetaTables.Sound.abs_sub_factorRow_swirl_le (hT : T.Sound) {M' α₁ Rb : ℕ}
    {R D cp cn g G : ℕ → ℕ} (hG : G = T.cos ∨ G = T.sin) (hg : ∀ k < L, g k < 2 * L + 2)
    (approx : ℝ) {n : ℕ} (hn : n < P + 1)
    (happrox : approx = ∑ m ∈ range M', ∑ l ∈ range L,
      (signedSlot 224 l (D m) : ℝ) / 2 ^ 120 * ((((R m : ℤ) - α₁ : ℤ) : ℝ) / 2 ^ 62) *
        ∑ k ∈ range L, (signedSlot 240 k (T.swirl l) : ℝ) / 2 ^ 0 *
          (((cp k : ℤ) - cn k : ℤ) : ℝ) *
            ((signedSlot 352 n (G (g k)) : ℝ) / 2 ^ 62))
    (hDrow : ∀ m < M', D m < 2 ^ (224 * L))
    (hD : ∀ m < M', ∀ l < L, (signedSlot 224 l (D m)).natAbs ≤ 2 ^ 125)
    (hR : ∀ m < M', ((R m : ℤ) - α₁).natAbs ≤ Rb) (hRb : M' * Rb < 2 ^ 98)
    (hc : ∀ k < L, ((cp k : ℤ) - cn k).natAbs ≤ T.cb) :
    |approx - (signedSlot 352 n (factorRow 224 L M' α₁ R D 240 L T.swirl
        0 352 (P + 1) T.bias cp cn fun k ↦ G (g k)) : ℝ) / 2 ^ 244| ≤ T.rowErr :=
  (abs_sub_factorRow_le (s₁ := 120) (s₂ := 62) (s₃ := 62) (Db := 2 ^ 125)
    (Kb := 2) (cb := T.cb) (Gb := 2 ^ 63) approx hn happrox hDrow hT.swirl_lt
    (hT.node_lt hG hg) hD hR
    (fun l hl k hk ↦ by
      rw [hT.swirl_slot l hl k hk, Int.natAbs_natCast]
      unfold swirlQuotientWeight
      split_ifs <;> norm_num)
    hc (hT.natAbs_node_le hG hg) (by norm_num) (firstStage_lt hRb)
    (secondStage_lt hRb hT.fit_small) hT.node_small hT.bias_small).trans
    (thirdStageSum_le (Nat.le_succ L) hc (hT.natAbs_node_le hG hg n hn))

/-- **The error of a factor row with the identity rows**, for sound tables with `L` modes and
`P` panels: if `approx` is the triple sum of the data slots over `2^120`, the `β` coefficients
over `2^62`, the identity, the integer factors and the node slots over `2^62`, then slot
`n ≤ P` of the factor row over `2^244` is within `T.rowErr` of `approx`. -/
theorem ThetaTables.Sound.abs_sub_factorRow_ident_le (hT : T.Sound) {M' α₁ Rb : ℕ}
    {R D cp cn g G : ℕ → ℕ} (hG : G = T.cos ∨ G = T.sin) (hg : ∀ k < L, g k < 2 * L + 2)
    (approx : ℝ) {n : ℕ} (hn : n < P + 1)
    (happrox : approx = ∑ m ∈ range M', ∑ l ∈ range L,
      (signedSlot 224 l (D m) : ℝ) / 2 ^ 120 * ((((R m : ℤ) - α₁ : ℤ) : ℝ) / 2 ^ 62) *
        ∑ k ∈ range L, (signedSlot 240 k (T.ident l) : ℝ) / 2 ^ 0 *
          (((cp k : ℤ) - cn k : ℤ) : ℝ) *
            ((signedSlot 352 n (G (g k)) : ℝ) / 2 ^ 62))
    (hDrow : ∀ m < M', D m < 2 ^ (224 * L))
    (hD : ∀ m < M', ∀ l < L, (signedSlot 224 l (D m)).natAbs ≤ 2 ^ 125)
    (hR : ∀ m < M', ((R m : ℤ) - α₁).natAbs ≤ Rb) (hRb : M' * Rb < 2 ^ 98)
    (hc : ∀ k < L, ((cp k : ℤ) - cn k).natAbs ≤ T.cb) :
    |approx - (signedSlot 352 n (factorRow 224 L M' α₁ R D 240 L T.ident
        0 352 (P + 1) T.bias cp cn fun k ↦ G (g k)) : ℝ) / 2 ^ 244| ≤ T.rowErr :=
  (abs_sub_factorRow_le (s₁ := 120) (s₂ := 62) (s₃ := 62) (Db := 2 ^ 125)
    (Kb := 1) (cb := T.cb) (Gb := 2 ^ 63) approx hn happrox hDrow hT.ident_lt
    (hT.node_lt hG hg) hD hR
    (fun l hl k hk ↦ by
      rw [hT.ident_slot l hl k hk]
      split_ifs <;> norm_num)
    hc (hT.natAbs_node_le hG hg) (by norm_num) (firstStage_lt hRb)
    (secondStage_lt hRb ((Nat.mul_le_mul_left _ (by norm_num)).trans_lt hT.fit_small))
    hT.node_small hT.bias_small).trans
    (thirdStageSum_le (Nat.le_succ L) hc (hT.natAbs_node_le hG hg n hn))

end NavierStokes.Nonuniqueness.Exact.Residual
